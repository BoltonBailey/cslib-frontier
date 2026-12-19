/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.InfluenceMaximization.IndependentCascade
public import CslibFrontier.Computability.Complexity.Problems.InfluenceMaximization.SharpThreshold
public import CslibFrontier.Computability.Complexity.Problems.InfluenceMaximization.GapInapprox

/-!
# Computational Hardness and Inapproximability of Network Influence Maximization

This module formalizes Exercise 24.3(a)–(b) of [Kleinberg2007] (Section 24.4, p. 623, and
Exercises, p. 632; originally [KempeKleinbergTardos2003]), establishing both `NP`-hardness of
exact influence maximization in the Independent Cascade Model and `NP`-hardness of
`n ^ (1 - ε)`-approximation in the General Threshold and Order-Independent Cascade Models.

The development is split across three focused public submodules re-exported here:

* `InfluenceMaximization.IndependentCascade`: encoded Independent Cascade networks (`ICEdge`,
  `ICNetwork`, `InfluenceMaxInstance`, `ICInfluence`), unit-weight live-edge evaluation
  (`influence_eq_card_liveReachable_of_unit`), and the bipartite reduction `VertexCover ≤ₚ
  ICInfluence` (`ICInfluence_npHard`, Exercise 24.3(a)).
* `InfluenceMaximization.SharpThreshold`: deterministic sharp-threshold networks
  (`SharpThresholdNetwork`, `SharpThresholdInstance`, `SharpThresholdInfluence`), exact match with
  [Kleinberg2007] Section 24.3 case (i) (`toCascadeModel_prob_eq`, `influence_eq_card_detFinal`),
  executable polynomial-time simulation (`detFinalBits`), and `SharpThresholdInfluence_mem_NP`.
* `InfluenceMaximization.GapInapprox`: the `n ^ (1 - ε)` gap promise problem
  (`GapSharpThresholdInfluence`), the three-layer amplifier reduction
  (`vertexCoverToSharpThreshold`), `GapSharpThresholdInfluence_npHard`,
  `SharpThresholdInfluence_npComplete`, and the algorithmic `P = NP` inapproximability corollaries
  (`P_eq_NP_of_sharpThreshold_valueApprox`, `P_eq_NP_of_sharpThreshold_approx`, Exercise 24.3(b)).

## Main definitions

* `Cslib.Complexity.ICEdge`, `Cslib.Complexity.ICNetwork`,
  `Cslib.Complexity.InfluenceMaxInstance`, `Cslib.Complexity.ICInfluence`: encoded Independent
  Cascade influence maximization problem and its `enc_structure` encodings.
* `Cslib.Complexity.SharpThresholdNetwork`, `Cslib.Complexity.SharpThresholdInstance`,
  `Cslib.Complexity.SharpThresholdInfluence`, `Cslib.Complexity.GapSharpThresholdInfluence`:
  encoded deterministic sharp-threshold General Threshold / Cascade networks, decision problem,
  and `n ^ (1 - ε)` gap promise problem.

## Main results

* `Cslib.Complexity.polyTimeReducible_VertexCover_ICInfluence`,
  `Cslib.Complexity.ICInfluence_npHard`: `NP`-hardness of Independent Cascade influence
  maximization ([Kleinberg2007], Section 24.4, p. 623, and Exercise 24.3(a), p. 632;
  [KempeKleinbergTardos2003]).
* `Cslib.Complexity.SharpThresholdNetwork.toCascadeModel_prob_eq`,
  `Cslib.Complexity.SharpThresholdNetwork.influence_eq_card_detFinal`: exact equivalence with
  [Kleinberg2007], Section 24.3 case (i) (p. 621), and deterministic evaluation of expected
  influence.
* `Cslib.Complexity.SharpThresholdInfluence_npComplete`: `NP`-completeness of sharp-threshold
  influence maximization.
* `Cslib.Complexity.polyTimeReducible_VertexCover_GapSharpThresholdInfluence`,
  `Cslib.Complexity.GapSharpThresholdInfluence_npHard`: `NP`-hardness of the `n ^ (1 - ε)`
  influence gap problem for every `0 < ε < 1` ([Kleinberg2007], Section 24.4, p. 623, and
  Exercise 24.3(b), p. 632; [KempeKleinbergTardos2003]).
* `Cslib.Complexity.P_eq_NP_of_sharpThreshold_approx`,
  `Cslib.Complexity.P_eq_NP_of_sharpThreshold_valueApprox`: for every `ε > 0`, any
  polynomial-time `n ^ (1 - ε)`-approximation algorithm for sharp-threshold General Threshold /
  Cascade influence maximization implies `P = NP`.

## References

* [KempeKleinbergTardos2003]
* [Kleinberg2007]
* [Karp1972]
-/
