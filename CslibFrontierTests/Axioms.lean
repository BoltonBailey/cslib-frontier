/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Algorithms.Lean.Sort.Bitonic.Trace
import CslibFrontier.Computability.Circuit.Boolean.Equality
import CslibFrontier.Computability.Circuit.Fusion.Homomorphism
import CslibFrontier.Computability.Circuit.Fusion.Semifilter
import CslibFrontier.Computability.Circuit.Iteration
import CslibFrontier.Computability.Circuit.Parallel
import CslibFrontier.Computability.Circuit.Replication
import CslibFrontier.Computability.DecisionTree.Basic
import CslibFrontier.Computability.DecisionTree.Leaves
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.RotationMap.TowerTable
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Padding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Equivalence
import CslibFrontier.Computability.PCP.Encoded.AddTrivial
import CslibFrontier.Computability.PCP.Encoded.Basic
import CslibFrontier.Computability.PCP.Encoded.Power
import CslibFrontier.Crypto.Computational.GeneratorXor
import CslibFrontier.Crypto.Computational.GoldreichLevin.Reduction
import CslibFrontier.Crypto.Computational.Pseudoentropy.Generator
import CslibFrontier.Foundations.Control.Monad.IsMonadHom.StateT
import CslibFrontier.Foundations.Data.BitString.List.Operations
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Languages.Probabilistic.Iteration
import CslibFrontier.Languages.Probabilistic.Simulation
import CslibFrontier.Logics.Propositional.CNF.Compact

/-!
# Named axiom guards

The named `#guard_msgs` checks below record the exact axioms of results that are meant to depend
on fewer axioms than the standard three (`propext`, `Classical.choice`, `Quot.sound`), for example
choice-free results.

The whole-library axiom audit covering every exported and private declaration across all
`CslibFrontier` modules runs via the compiled executable `lake exe check_axioms`
(`scripts/CheckAxioms.lean`) during CI post-build audits and `scripts/full_check.py`. A named guard
is added only for a strictly-fewer-axioms result, in the epic's own test module rather than here.
-/

namespace CslibFrontierTests.Axioms

/--
info: 'Cslib.Circuits.Fusion.length_andPairs' depends on axioms:
[propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Circuits.Fusion.length_andPairs

/--
info: 'Cslib.Circuits.Fusion.Atom.preserves_map_iff' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Circuits.Fusion.Atom.preserves_map_iff

/--
info: 'Cslib.OracleComp.run_interpret_iterate' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.OracleComp.run_interpret_iterate

/--
info: 'Turing.MultiTapeMachine.ntmEquiv' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Turing.MultiTapeMachine.ntmEquiv

/--
info: 'Cslib.Crypto.GoldreichLevin.checkCandidates_correct' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.GoldreichLevin.checkCandidates_correct

end CslibFrontierTests.Axioms

/--
info: 'Cslib.OracleComp.map_run_interpret' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.OracleComp.map_run_interpret

/--
info: 'Cslib.IsMonadHom.stateT' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.IsMonadHom.stateT

/--
info: 'Cslib.BitString.word_eq_of_padWord_eq' depends on axioms:
[propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.word_eq_of_padWord_eq

/--
info: 'Cslib.RotationMap.TowerTable.valid_initial' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.RotationMap.TowerTable.valid_initial

/--
info: 'Cslib.PCP.Encoded.Graph.isWellFormed_eq_true' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.PCP.Encoded.Graph.isWellFormed_eq_true

/--
info: 'Cslib.PCP.Encoded.Graph.checkEdge_eq_true_iff' depends on axioms:
[propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.PCP.Encoded.Graph.checkEdge_eq_true_iff

/--
info: 'Cslib.PCP.Encoded.Graph.toFiniteGraph_map' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.PCP.Encoded.Graph.toFiniteGraph_map

/--
info: 'Cslib.PCP.Encoded.Graph.WellFormed.addTrivial' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.PCP.Encoded.Graph.WellFormed.addTrivial

/--
info: 'Cslib.PCP.Encoded.Graph.WellFormed.addLoops' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.PCP.Encoded.Graph.WellFormed.addLoops

/--
info: 'Cslib.PCP.Encoded.Graph.toGraph_eq_comap' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.PCP.Encoded.Graph.toGraph_eq_comap

/--
info: 'Cslib.BitString.length_listXor' depends on axioms:
[propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.length_listXor

/--
info: 'Cslib.Crypto.GeneratorXor.length_generate' depends on axioms:
[propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.GeneratorXor.length_generate

/--
info: 'Cslib.Crypto.Pseudoentropy.EntropyGrid.length_combinedGenerate' depends on axioms:
[propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.Pseudoentropy.EntropyGrid.length_combinedGenerate

/-! ### Executable PCP powering, composition, and one amplification round -/

/--
info: 'Cslib.PCP.Encoded.Graph.length_edges_powerPreprocess' depends on axioms:
[propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.PCP.Encoded.Graph.length_edges_powerPreprocess

/--
info: 'Cslib.Logic.PL.CNF.mem_vars_compact_lt' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Logic.PL.CNF.mem_vars_compact_lt

/-- info: 'Cslib.Encoding.encSum' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Turing.MultiTapeTM.encSum

/--
info: 'Cslib.Circuits.Circuit.cost_program_replicate' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Circuits.Circuit.cost_program_replicate

/--
info: 'Cslib.Circuits.Circuit.cost_program_parallel' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Circuits.Circuit.cost_program_parallel

/--
info: 'Cslib.Circuits.Formula.eval_equalBits_iff' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Circuits.Formula.eval_equalBits_iff

/--
info: 'List.Perm.exists_ofFn_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms List.Perm.exists_ofFn_iff

/--
info: 'Cslib.BitonicSort.unrouteSort_routeSort' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitonicSort.unrouteSort_routeSort

/--
info: 'Cslib.BitonicSort.routeSort_unrouteSort' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitonicSort.routeSort_unrouteSort

/--
info: 'Cslib.BitonicSort.routeSort_sortTrace' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitonicSort.routeSort_sortTrace

/--
info: 'Cslib.BitonicSort.unrouteSort_comp_sort' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitonicSort.unrouteSort_comp_sort

/--
info: 'Cslib.BitonicSort.two_mul_mergeTraceSize' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitonicSort.two_mul_mergeTraceSize

/--
info: 'Cslib.BitonicSort.four_mul_sortTraceSize' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitonicSort.four_mul_sortTraceSize

/--
info: 'Cslib.BitonicSort.unrouteSort_rel_sort' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitonicSort.unrouteSort_rel_sort

/-- info: 'Cslib.DecisionTree.eval_mapQueries' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Cslib.DecisionTree.eval_mapQueries

/-- info: 'Cslib.DecisionTree.depth_mapQueries' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Cslib.DecisionTree.depth_mapQueries

/-- info: 'Cslib.DecisionTree.leafCount_mapQueries' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Cslib.DecisionTree.leafCount_mapQueries

/-- info: 'Cslib.Circuits.Circuit.cost_program_iterate' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Circuits.Circuit.cost_program_iterate
