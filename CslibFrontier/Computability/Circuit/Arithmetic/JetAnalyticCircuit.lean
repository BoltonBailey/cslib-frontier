/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.JetAnalyticCircuit.JetAlgebra
public import CslibFrontier.Computability.Circuit.Arithmetic.JetAnalyticCircuit.AnalyticJets
public import CslibFrontier.Computability.Circuit.Arithmetic.JetAnalyticCircuit.Circuit
public import CslibFrontier.Computability.Circuit.Arithmetic.JetAnalyticCircuit.SPBridge

/-!
# Truncated Polynomial Jets, Origin-Regular Division, and Analytic Oracle Circuits

Barrel re-exporting the four public submodules under `JetAnalyticCircuit/`:

* `CslibFrontier.Computability.Circuit.Arithmetic.JetAnalyticCircuit.JetAlgebra`: degree-`≤ D`
  truncated jet multiplication (`mulTrunc`), powering (`powTrunc`), vanishing-constant nilpotency
  (`HasZeroConst`, `powTrunc_eq_zero_of_hasZeroConst`), origin-regularity (`IsOriginRegular`), and
  geometric-series truncated inversion (`invTrunc`, `mulTrunc_invTrunc_self`,
  `eq_invTrunc_of_mulTrunc_eq_one`, `invTrunc_mulTrunc`).
* `CslibFrontier.Computability.Circuit.Arithmetic.JetAnalyticCircuit.AnalyticJets`: generalized
  binomial coefficients (`genBinom`) and truncated analytic oracle jets (`expTrunc`,
  `logOneAddTrunc`, `powOneAddTrunc`) satisfying `expTrunc_add`, `expTrunc_neg`,
  `invTrunc_expTrunc`, `powOneAddTrunc_add_exp`, `powOneAddTrunc_natCast`,
  `powOneAddTrunc_neg_one`, `expTrunc_logOneAddTrunc`, `logOneAddTrunc_expTrunc_sub_one`, and
  `logOneAddTrunc_mulTrunc` over characteristic-zero fields.
* `CslibFrontier.Computability.Circuit.Arithmetic.JetAnalyticCircuit.Circuit`: topologically
  ordered unlayered DAG circuits with origin-regular division and analytic jet oracles
  (`JetAnalyticGate`, `JetAnalyticCircuit`), bottom-up folding (`foldPrefix`, `foldNode`),
  degree-independent origin well-formedness (`IsOriginWellFormed`,
  `isOriginWellFormed_iff_of_degree`), truncation monotonicity (`evalJet_trunc_mono`), and
  base-change / renaming equivariance (`evalJet_mapRing`, `evalJet_renameVars`).
* `CslibFrontier.Computability.Circuit.Arithmetic.JetAnalyticCircuit.SPBridge`: exact simulation
  embedding every unbounded fan-in `SPCircuit K N` into `JetAnalyticCircuit K (Fin N)`
  (`JetAnalyticCircuit.ofSPCircuit`, `JetAnalyticCircuit.evalJet_ofSPCircuit`).
-/
