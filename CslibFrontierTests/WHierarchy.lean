/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Certificate
import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.Clique
import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.DominatingSet
import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.IndependentSet
import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.ShortTMAcceptance
import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.XP

/-! Concrete tests for the W-hierarchy (`W[1]`, `W[2]`, `W[P]`, `XP`), weft/depth, weighted circuit
satisfiability, weft-one and weft-two certificates, and the `WCS → Clique`, `IndependentSet → WCS`,
`DominatingSet → WCS` and `WCS → DominatingSet` reductions.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.WHierarchy

section CircuitsAndIndependentSet

open Cslib Cslib.Complexity Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM

private def and3 : Σ n, Circuit Unbounded.signature n 1 :=
  ⟨3, ⟨Program.empty.gate ⟨.and 3, fun i => .input i⟩, fun _ => .gate 0⟩⟩

private def or2 : Σ n, Circuit Unbounded.signature n 1 :=
  ⟨2, ⟨Program.empty.gate ⟨.or 2, fun i => .input i⟩, fun _ => .gate 0⟩⟩

private def parallelAnd3 : Σ n, Circuit Unbounded.signature n 1 :=
  ⟨3, ⟨(((Program.empty : Program Unbounded.signature 3 0).gate
    ⟨.and 3, fun i => .input i⟩).gate ⟨.and 3, fun i => .input i⟩).gate
    ⟨.or 2, ![.gate 0, .gate 1]⟩, fun _ => .gate 2⟩⟩

private def seriesAnd3 : Σ n, Circuit Unbounded.signature n 1 :=
  ⟨3, ⟨((Program.empty : Program Unbounded.signature 3 0).gate
    ⟨.and 3, fun i => .input i⟩).gate ⟨.and 3, ![.gate 0, .input 1, .input 2]⟩, fun _ => .gate 1⟩⟩

private def K3 : Graph := ⟨[0, 1, 2], [(0, 1), (1, 2), (0, 2)]⟩

example : and3.2.weft = 1 ∧ and3.2.depth = 1 ∧ or2.2.weft = 0 ∧ or2.2.depth = 1 ∧
    WCS.trueCircuit.2.weft = 0 ∧ WCS.trueCircuit.2.depth = 1 ∧
    parallelAnd3.2.weft = 1 ∧ parallelAnd3.2.depth = 2 ∧
    seriesAnd3.2.weft = 2 ∧ seriesAnd3.2.depth = 2 ∧
    IndependentSet.edgeIndices K3 = [(0, 1), (1, 2), (0, 2)] ∧
    IndependentSet.edgeIndices ⟨[0, 1], [(0, 5)]⟩ = [] := by decide

example : (⟨and3, 3⟩ : WeightedCircuitSATInstance) ∈ WeightedCircuitSAT ∧
    (⟨and3, 2⟩ : WeightedCircuitSATInstance) ∉ WeightedCircuitSAT ∧
    (⟨seriesAnd3, 3⟩ : WeightedCircuitSATInstance) ∈ WeightedCircuitSAT ∧
    (⟨seriesAnd3, 2⟩ : WeightedCircuitSATInstance) ∉ WeightedCircuitSAT ∧
    (⟨seriesAnd3, 4⟩ : WeightedCircuitSATInstance) ∉ WeightedCircuitSAT ∧
    (⟨WCS.trueCircuit, 0⟩ : WeightedCircuitSATInstance) ∈ WeightedCircuitSAT ∧
    (⟨WCS.trueCircuit, 1⟩ : WeightedCircuitSATInstance) ∉ WeightedCircuitSAT ∧
    (⟨WCS.falseCircuit, 0⟩ : WeightedCircuitSATInstance) ∉ WeightedCircuitSAT := by
  refine ⟨⟨fun _ => true, by decide, by decide⟩, ?_,
    ⟨fun _ => true, by decide, by decide⟩, ?_, ?_,
    ⟨fun _ => false, by simp [BitString.weight], rfl⟩, ?_, fun ⟨_, _, hx⟩ => Bool.false_ne_true hx⟩
  · rintro ⟨x, hk, hx⟩; revert hk hx; revert x; unfold BitString.weight; decide
  · rintro ⟨x, hk, hx⟩; revert hk hx; revert x; unfold BitString.weight; decide
  · rintro ⟨x, hk, -⟩; change BitString.weight x = 4 at hk
    exact absurd (hk ▸ BitString.weight_le_length x : 4 ≤ seriesAnd3.1) (by decide)
  · rintro ⟨x, hk, -⟩; change BitString.weight x = 1 at hk
    have hle : BitString.weight x ≤ WCS.trueCircuit.1 := BitString.weight_le_length x
    have h0 : WCS.trueCircuit.1 = 0 := rfl; omega

example : IndependentSet.toWCS ⟨K3, 1⟩ ∈ WCS 1 3 ∧
    (⟨K3, 2⟩ : IndependentSetInstance) ∉ IndependentSet ∧
    (⟨⟨[0, 1], [(0, 5)]⟩, 2⟩ : IndependentSetInstance) ∈ IndependentSet ∧
    (⟨⟨[0], [(0, 0)]⟩, 1⟩ : IndependentSetInstance) ∈ IndependentSet := by
  refine ⟨⟨fun i => decide (i.val = 0), by decide, by
      dsimp [IndependentSet.toWCS]; rw [IndependentSet.eval_toCircuit]; decide⟩, ?_, ?_, ?_⟩
  · rw [← IndependentSet.toWCS_mem_WCS_iff]
    rintro ⟨x, hk, hx⟩; dsimp [IndependentSet.toWCS] at x hk hx
    rw [IndependentSet.eval_toCircuit] at hx; revert x; decide
  · rw [← IndependentSet.toWCS_mem_WCS_iff]
    exact ⟨fun _ => true, by decide, by
      dsimp [IndependentSet.toWCS]; rw [IndependentSet.eval_toCircuit]; decide⟩
  · rw [← IndependentSet.toWCS_mem_WCS_iff]
    exact ⟨fun _ => true, by decide, by
      dsimp [IndependentSet.toWCS]; rw [IndependentSet.eval_toCircuit]; decide⟩

end CircuitsAndIndependentSet

section CliqueAndCertificates

open Cslib Cslib.Complexity Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.Unbounded WCS WCS.ToClique
open Cslib.ForMathlib.List (listsUpTo)

private def and3Gates : List (Unbounded.Op × List ℕ) := [(.and 3, [0, 1, 2])]
private def andOfOrs : List (Unbounded.Op × List ℕ) :=
  [(.or 2, [0, 1]), (.or 2, [2, 3]), (.or 2, [4, 5]), (.and 3, [6, 7, 8])]

private def weftAnd3 : WeftCircuit 1 1 :=
  ⟨⟨3, ⟨Program.empty.gate ⟨.and 3, fun i => .input i⟩, fun _ => .gate 0⟩⟩, by decide, by decide⟩

private def fst2 : WeftCircuit 1 0 :=
  ⟨⟨2, ⟨Program.empty, fun _ => .input 0⟩⟩, by decide, by decide⟩

example : kleeneOp (.and 3) [some true, none, some false] = some false ∧
    kleeneOp (.and 3) [some true, some true, some true] = some true ∧
    kleeneOp (.and 3) [some true, none, some true] = none ∧
    kleeneOp (.or 2) [none, some true] = some true ∧
    kleeneEval [some true, none] [(.not, [0]), (.or 2, [1, 2])] =
      [some true, none, some false, none] ∧
    WeftOne.claimsValid 0 3 and3Gates 3 [(3, true)] = true ∧
    WeftOne.claimChecks 3 and3Gates (3, true) = [(0, true), (1, true), (2, true)] ∧
    WeftOne.claimsValid 0 3 and3Gates 3 [] = false ∧
    WeftOne.claimsValid 0 3 and3Gates 3 [(3, false)] = false ∧
    WeftOne.claimChecks 3 and3Gates (3, false) = [] ∧
    WeftOne.smallDepths 1 6 andOfOrs = [0, 0, 0, 0, 0, 0, 1, 1, 1, 2] ∧
    WeftOne.claimsValid 1 6 andOfOrs 9 [(9, true)] = true ∧
    WeftOne.claimsValid 0 6 andOfOrs 9 [(9, true)] = false ∧
    listsUpTo [0, 1] 2 = [[], [0], [0, 0], [0, 1], [1], [1, 0], [1, 1]] ∧
    listsUpTo (List.range 3) 0 = [[]] ∧
    know 2 [(0, 1)] 1 = some true ∧ know 2 [(0, 1)] 0 = some false ∧
    know 2 [(0, 1)] 2 = none ∧ know 2 [(0, 1), (1, 3)] 2 = some false ∧
    know 2 [(0, 1), (1, 3)] 4 = some false ∧ know 0 [] 5 = some false ∧
    consistent [(0, 1)] [(1, 3)] = true ∧ consistent [(0, 1)] [(0, 2)] = false ∧
    consistent [(0, 3)] [(1, 1)] = false ∧ size 0 3 1 = 4 ∧ size 0 3 5 = 22 ∧
    (toClique ⟨fst2, 0⟩).graph.vertices.length = 2 ∧
    (toClique ⟨fst2, 0⟩).graph.edges = [] ∧ (toClique ⟨fst2, 0⟩).m = 2 ∧
    (toClique ⟨fst2, 1⟩).graph.vertices.length = 8 ∧ (toClique ⟨fst2, 1⟩).m = 4 := by decide

example : (⟨Graph.ofAdj [0, 1, 2] fun a b => a != b, 3⟩ : CliqueInstance) ∈ Clique ∧
    (⟨Graph.ofAdj [0, 1, 2] fun a b => a != b && a % 2 == 0 && b % 2 == 0, 3⟩ :
      CliqueInstance) ∉ Clique ∧
    toClique ⟨weftAnd3, 3⟩ ∈ Clique ∧ toClique ⟨weftAnd3, 2⟩ ∉ Clique ∧
    toClique ⟨fst2, 0⟩ ∉ Clique ∧ toClique ⟨fst2, 1⟩ ∈ Clique := by
  refine ⟨by
      rw [Graph.mem_Clique_ofAdj_iff_entries (fun _ => by simp)]
      exact ⟨{0, 1, 2}, by decide, by decide, by decide⟩,
    ?_,
    (toClique_mem_Clique_iff _).2 ⟨fun _ => true, by decide, by decide⟩,
    by
      rw [toClique_mem_Clique_iff]
      rintro ⟨x, hk, hx⟩
      revert hk hx
      revert x
      unfold BitString.weight
      decide,
    by
      rw [toClique_mem_Clique_iff]
      rintro ⟨x, hk, hx⟩
      revert hk hx
      revert x
      unfold BitString.weight
      decide,
    (toClique_mem_Clique_iff _).2 ⟨fun i => decide (i.val = 0), by decide, by decide⟩⟩
  rw [Graph.mem_Clique_ofAdj_iff_entries (fun _ => by simp)]
  rintro ⟨T, hT, hTv, hTadj⟩
  have hsub : T ⊆ {0, 1, 2} := fun v hv => by simpa using hTv v hv
  have h1 : (1 : ℕ) ∉ T := fun h1 => by
    obtain ⟨w, hw, hw1⟩ : ∃ w ∈ T, w ≠ 1 := by
      by_contra! h
      have := Finset.card_le_card (show T ⊆ {1} from fun v hv => by simpa using h v hv)
      simp at this
      omega
    have := hTadj 1 h1 w hw hw1.symm
    simp at this
  have hle : T.card ≤ ({0, 2} : Finset ℕ).card := Finset.card_le_card fun v hv => by
    have := hsub hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
    rcases this with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd hv h1
    · exact Or.inr rfl
  simp at hle
  omega

end CliqueAndCertificates

section DominatingSet

open Cslib Cslib.Complexity Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.Unbounded WCS WCS.ToDominatingSet

private def P4 : Graph := ⟨[0, 1, 2, 3], [(0, 1), (1, 2), (2, 3)]⟩

private def first : WeftCircuit 2 0 :=
  ⟨⟨2, ⟨Program.empty, fun _ => .input 0⟩⟩, by decide, by decide⟩

private def nestedAnd3 : WeftCircuit 2 2 := ⟨seriesAnd3, by decide, by decide⟩

-- Closed neighborhoods contain their vertex, and ignore undeclared vertices and repetitions.
example : DominatingSet.closedNeighborhoods P4 = [[0, 1], [0, 1, 2], [1, 2, 3], [2, 3]] ∧
    DominatingSet.closedNeighborhoods ⟨[4, 7], []⟩ = [[0], [1]] ∧
    DominatingSet.closedNeighborhoods ⟨[0, 0], [(0, 0), (0, 5)]⟩ = [[0]] := by decide

example : DominatingSet.circuitCode ⟨[], []⟩ = ([(.and 0, [])], [0]) ∧
    DominatingSet.circuitCode ⟨[4, 7], [(4, 7)]⟩ =
      ([(.or 2, [0, 1]), (.or 2, [0, 1]), (.and 2, [2, 3])], [4]) := by
  simp only [DominatingSet.circuitCode_eq]
  decide

private theorem mem_WCS_iff {G : Graph} {k : ℕ} : DominatingSet.toWCS ⟨G, k⟩ ∈ WCS 2 2 ↔
    ∃ S ∈ G.vertices.toFinset.powerset, S.card = k ∧ DominatingSet.isDominating G S.toList := by
  rw [DominatingSet.toWCS_mem_WCS_iff, mem_DominatingSet_iff]
  refine exists_congr fun S => ?_
  rw [DominatingSet.isDominating_eq_true_iff]
  simp only [Finset.mem_powerset, Finset.subset_iff, List.mem_toFinset, Finset.mem_toList]
  tauto

-- The empty graph is dominated by no vertices, and by no positive number of them; an isolated
-- vertex must be chosen; one vertex of a clique dominates, and not more vertices than there are;
-- the path on four vertices needs two.
example : DominatingSet.toWCS ⟨⟨[], []⟩, 0⟩ ∈ WCS 2 2 ∧
    DominatingSet.toWCS ⟨⟨[], []⟩, 1⟩ ∉ WCS 2 2 ∧
    DominatingSet.toWCS ⟨⟨[4], []⟩, 0⟩ ∉ WCS 2 2 ∧ DominatingSet.toWCS ⟨⟨[4], []⟩, 1⟩ ∈ WCS 2 2 ∧
    DominatingSet.toWCS ⟨K3, 0⟩ ∉ WCS 2 2 ∧ DominatingSet.toWCS ⟨K3, 1⟩ ∈ WCS 2 2 ∧
    DominatingSet.toWCS ⟨K3, 3⟩ ∈ WCS 2 2 ∧ DominatingSet.toWCS ⟨K3, 4⟩ ∉ WCS 2 2 ∧
    DominatingSet.toWCS ⟨P4, 1⟩ ∉ WCS 2 2 ∧ DominatingSet.toWCS ⟨P4, 2⟩ ∈ WCS 2 2 := by
  simp only [mem_WCS_iff, DominatingSet.isDominating_eq_true_iff, Finset.mem_toList,
    ← Graph.adjBool_eq_true_iff]
  decide

-- Weft two is not light, and weft one is; `lightWire` inherits `rawDepthWithTable`'s `0` default on
-- malformed gate references while `WeftOne.smallDepths` keeps its `d + 1` rejection default, and
-- the refuter of a true input claims it false.
example : Circuit.rawDepthWithTable (largeGateCost Unbounded.signature) 3
      [(.and 3, [0, 1, 2]), (.and 3, [3, 1, 2])] = [0, 0, 0, 1, 2] ∧
    lightWire 1 3 [(.and 3, [0, 1, 2]), (.and 3, [3, 1, 2])] 3 = true ∧
    lightWire 0 3 [(.and 3, [0, 1, 2]), (.and 3, [3, 1, 2])] 3 = false ∧
    lightWire 2 3 [(.and 3, [0, 1, 2]), (.and 3, [3, 1, 2])] 4 = false ∧
    lightWire 2 3 [(.and 3, [0, 1, 2]), (.and 3, [3, 1, 2])] 5 = false ∧
    lightWire 1 0 [(.not, [0])] 0 = true ∧
    WeftOne.smallDepths 1 0 [(.not, [0])] = [2] ∧
    outerCerts 0 2 [] 0 = [[(0, true)]] ∧ refuters 0 2 [] [(0, true)] = [[(0, false)]] ∧
    (toDominatingSet ⟨first, 0⟩).bound = 2 ∧
    (toDominatingSet ⟨first, 1⟩).bound = 4 := by decide

example : (toDominatingSet ⟨first, 0⟩).graph.vertices.length = 10 ∧
    (toDominatingSet ⟨first, 1⟩).graph.vertices.length = 60 := by
  simp only [toDominatingSet, ToDominatingSet.graph, DominatingSet.vertices_selectionGraph,
    List.length_range]
  decide

example : toDominatingSet ⟨first, 0⟩ ∉ DominatingSet ∧ toDominatingSet ⟨first, 1⟩ ∈ DominatingSet ∧
    toDominatingSet ⟨first, 3⟩ ∉ DominatingSet ∧
    toDominatingSet ⟨nestedAnd3, 3⟩ ∈ DominatingSet ∧
    toDominatingSet ⟨nestedAnd3, 2⟩ ∉ DominatingSet := by
  simp only [toDominatingSet_mem_iff, mem_WCS, Circuit.SatisfiableWithWeight]
  unfold BitString.weight
  decide

end DominatingSet

section ShortTMAcceptance

open Cslib.Complexity

/-- Machine that accepts immediately in state `0`, with an outgoing rule leaving `0`. -/
private def immediateWithExit : SingleTapeNTMDesc :=
  ⟨0, [0], [⟨0, none, 1, some 5, .pos⟩]⟩

/-- Machine that writes `9` at cell `0`, moves left to cell `-1` (blank), stays once while writing
`4`, moves right back to cell `0`, erases `9` to blank, stays, and accepts only upon reading that
blank (5 steps total). -/
private def twoWayOverwrite : SingleTapeNTMDesc :=
  ⟨0, [5],
    [⟨0, some 1, 1, some 9, .neg⟩,
     ⟨1, none, 2, some 4, .zero⟩,
     ⟨2, some 4, 3, some 4, .pos⟩,
     ⟨3, some 9, 4, none, .zero⟩,
     ⟨4, none, 5, none, .pos⟩]⟩

/-- Nondeterministic machine that branches at state `0`: one branch dies in state `2`, the other
reads `2` at cell `1` and accepts in state `3` (with a duplicate rule in the table). -/
private def branching : SingleTapeNTMDesc :=
  ⟨0, [3],
    [⟨0, some 1, 2, some 1, .pos⟩,
     ⟨0, some 1, 1, some 1, .pos⟩,
     ⟨0, some 1, 1, some 1, .pos⟩,
     ⟨1, some 2, 3, none, .neg⟩]⟩

/-- Executable `decide` checks across the `module` boundary: `k = 0`, empty machine, outgoing rule
from an accepting state, left-of-origin movement, stay moves, blank overwrite, nondeterministic
branching, duplicate rules, and tight step bounds. -/
example :
    (⟨immediateWithExit, [], 0⟩ : ShortTMAcceptanceInstance) ∈ ShortTMAcceptance ∧
    (⟨immediateWithExit, [], 3⟩ : ShortTMAcceptanceInstance) ∈ ShortTMAcceptance ∧
    (⟨⟨0, [], []⟩, [], 0⟩ : ShortTMAcceptanceInstance) ∉ ShortTMAcceptance ∧
    (⟨⟨0, [], []⟩, [1, 2], 4⟩ : ShortTMAcceptanceInstance) ∉ ShortTMAcceptance ∧
    (⟨twoWayOverwrite, [1], 5⟩ : ShortTMAcceptanceInstance) ∈ ShortTMAcceptance ∧
    (⟨twoWayOverwrite, [1], 4⟩ : ShortTMAcceptanceInstance) ∉ ShortTMAcceptance ∧
    (⟨twoWayOverwrite, [], 5⟩ : ShortTMAcceptanceInstance) ∉ ShortTMAcceptance ∧
    (⟨branching, [1, 2, 99], 2⟩ : ShortTMAcceptanceInstance) ∈ ShortTMAcceptance ∧
    (⟨branching, [1, 2], 1⟩ : ShortTMAcceptanceInstance) ∉ ShortTMAcceptance ∧
    (⟨branching, [1, 3], 2⟩ : ShortTMAcceptanceInstance) ∉ ShortTMAcceptance := by
  decide

end ShortTMAcceptance

end CslibFrontierTests.WHierarchy
