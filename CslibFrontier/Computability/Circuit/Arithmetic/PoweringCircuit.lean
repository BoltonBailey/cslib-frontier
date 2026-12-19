/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.PoweringCircuit.Acyclic
public import CslibFrontier.Computability.Circuit.Arithmetic.PoweringCircuit.Basic
public import CslibFrontier.Computability.Circuit.Arithmetic.PoweringCircuit.SPCircuit
public import CslibFrontier.Computability.Circuit.Arithmetic.PoweringCircuit.Structure

/-!
# Unlayered unbounded-fan-in powering algebraic circuits

Umbrella module re-exporting `Cslib.Circuits.Arithmetic.PoweringCircuit`, an unlayered
unbounded-fan-in powering algebraic DAG over a coefficient type `R` and arbitrary variable index
type `σ`, organized into four focused submodules:

* `CslibFrontier.Computability.Circuit.Arithmetic.PoweringCircuit.Basic`: `PoweringGate`,
  `PoweringCircuit`, gate-level operations, bottom-up node recursion (`foldNodes`,
  `node_induction`), and generic/formal/pointwise semantics.
* `CslibFrontier.Computability.Circuit.Arithmetic.PoweringCircuit.Structure`: size, wire, fan-in,
  depth, product-depth, alternating-depth, and degree-bound measures, depth-hierarchy and
  total-degree bounds, structural predicates (`IsStandardSumProd`, `IsStrictAlt`,
  `HasPosExponents`, `IsSimple`), leaf constructors (`constCircuit`, `varCircuit`), and
  transformations (`mapRing`, `renameVars`, `assignVars`).
* `CslibFrontier.Computability.Circuit.Arithmetic.PoweringCircuit.Acyclic`: topological compilation
  from rank-acyclic DAGs (`ofAcyclic`).
* `CslibFrontier.Computability.Circuit.Arithmetic.PoweringCircuit.SPCircuit`: exact bridge from
  `SPCircuit` (`ofSPCircuit`).

## References

* [N. Limaye, S. Srinivasan, S. Tavenas, *Superpolynomial lower bounds against low-depth algebraic
  circuits*][LimayeSrinivasanTavenas2021], ECCC TR21-081 revision 1, §1
-/
