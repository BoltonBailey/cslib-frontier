/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.GridTransfer
import CslibFrontier.Computability.Complexity.Classes.NP.Closure
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Realization.Equivalence
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.PolyTime.Graph.RotationSystem
import CslibFrontier.Tactic.PolyTime

/-!
# NP-completeness of the planar Hamiltonicity languages

The yes sets are decision languages under the ordinary listed-graph encoding. A rotation
certificate verifies planarity and declared endpoints. Polynomial-time checks verify the remaining
simple-graph and degree conditions, and the existing cycle verifiers establish Hamiltonicity.
-/

public section

namespace Cslib.Complexity.Plesnik

open Turing.MultiTapeTM

private def orderedEdge (e : ℕ × ℕ) : ℕ × ℕ :=
  if e.1 ≤ e.2 then e else e.swap

private theorem unordered_orderedEdge (e : ℕ × ℕ) :
    s((orderedEdge e).1, (orderedEdge e).2) = s(e.1, e.2) := by
  unfold orderedEdge
  split
  · rfl
  · exact Sym2.eq_swap

private theorem orderedEdge_swap (e : ℕ × ℕ) : orderedEdge e.swap = orderedEdge e := by
  obtain ⟨u, v⟩ := e
  rcases lt_trichotomy u v with h | rfl | h
  · simp [orderedEdge, h.le, h.not_ge]
  · simp [orderedEdge]
  · simp [orderedEdge, h.le, h.not_ge]

private theorem orderedEdge_eq_iff (e f : ℕ × ℕ) :
    orderedEdge e = orderedEdge f ↔ s(e.1, e.2) = s(f.1, f.2) := by
  constructor
  · intro h
    rw [← unordered_orderedEdge e, ← unordered_orderedEdge f, h]
  · intro h
    rcases Sym2.mk_eq_mk_iff.mp h with rfl | rfl
    · rfl
    · exact orderedEdge_swap _

private def graphConditions (undirected : Bool) (G : Graph) : Bool :=
  decide G.vertices.Nodup &&
    decide ((if undirected then G.edges.map orderedEdge else G.edges).Nodup) &&
    (G.edges.all fun e => !(e.1 == e.2)) &&
    (G.vertices.all fun v => if undirected then
      decide (G.edges.countP (fun e => e.1 == v || e.2 == v) ≤ 3)
      else decide (G.edges.countP (fun e => e.1 == v) ≤ 2) &&
        decide (G.edges.countP (fun e => e.2 == v) ≤ 2))

attribute [local fun_prop] ComputableInPolyTime.decide_nodup

private theorem graphConditions_polyTime (undirected : Bool) :
    ComputableInPolyTime (graphConditions undirected) encGraph encBool := by
  cases undirected
  · polytime [graphConditions]
  · polytime [graphConditions, orderedEdge, Prod.swap]

private theorem graphConditions_eq_true_iff (undirected : Bool) (G : Graph) :
    graphConditions undirected G = true ↔ G.vertices.Nodup ∧
      (if undirected then (G.edges.map fun e => s(e.1, e.2)).Nodup else G.edges.Nodup) ∧
      (∀ e ∈ G.edges, e.1 ≠ e.2) ∧
      ∀ v ∈ G.vertices, if undirected then
        G.edges.countP (fun e => e.1 == v || e.2 == v) ≤ 3
        else G.edges.countP (fun e => e.1 == v) ≤ 2 ∧ G.edges.countP (fun e => e.2 == v) ≤ 2 := by
  cases undirected <;>
    simp [graphConditions, List.Nodup, List.pairwise_map, orderedEdge_eq_iff, and_assoc]

private theorem incidenceVertices_declared_iff (G : Graph) :
    (∀ v ∈ G.incidenceVertices, v ∈ G.vertices) ↔
      ∀ e ∈ G.edges, e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices := by
  simp only [Graph.incidenceVertices, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro h e he
    exact ⟨h _ ⟨e, he, Or.inl rfl⟩, h _ ⟨e, he, Or.inr rfl⟩⟩
  · rintro h _ ⟨e, he, rfl | rfl⟩
    · exact (h e he).1
    · exact (h e he).2

private theorem declared_polygonal_mem_NP :
    {G : Graph | (∀ e ∈ G.edges, e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices) ∧
      ∃ D : Graph.PolygonalDrawing G, D.IsEmbedding} ∈ NP encGraph := by
  convert Graph.RotationCertificate.numericalGenusZero_mem_NP using 1
  ext G
  simp only [Set.mem_ofPred_eq, incidenceVertices_declared_iff]
  refine and_congr_right fun declared => ?_
  exact (Graph.RotationSystem.exists_numericalGenusZero_iff_exists_polygonalDrawing
    ((incidenceVertices_declared_iff G).mpr declared)).symm

private theorem planarSimpleHamiltonian_yes_mem_NP (undirected : Bool) :
    (if undirected then planarSimpleUndirHamiltonian else planarSimpleDirHamiltonian).yes ∈
      NP encGraph := by
  let cycles := if undirected then HamCycle else DirHamCycle
  have hcycles : cycles ∈ NP encGraph := by
    cases undirected
    · exact DirHamCycle.mem_NP
    · exact HamCycle.mem_NP
  have checked : {G | graphConditions undirected G = true} ∈ P encGraph :=
    ⟨graphConditions undirected, graphConditions_polyTime undirected, fun _ => Iff.rfl⟩
  have hmem := inter_mem_NP (inter_mem_NP hcycles declared_polygonal_mem_NP)
    (P_subset_NP checked)
  convert hmem using 1
  ext G
  cases undirected
  · simp only [cycles, Bool.false_eq_true, ite_false, planarSimpleDirHamiltonian,
      PromiseProblem.yes_restrict, Set.mem_inter_iff, Set.mem_ofPred_eq, planarHamiltonian,
      AdmissibleGraph, graphConditions_eq_true_iff, imp_and, forall_and]
    tauto
  · simp only [cycles, ite_true, planarSimpleUndirHamiltonian, PromiseProblem.yes_restrict,
      Set.mem_inter_iff, Set.mem_ofPred_eq, planarHamiltonian, AdmissibleGraph,
      graphConditions_eq_true_iff, imp_and, forall_and]
    tauto

/-- The language of simple planar digraphs of in- and outdegree at most two with a directed
Hamiltonian cycle is NP-complete under the ordinary listed-graph encoding. -/
theorem planarDirHamiltonian_yes_npComplete :
    NPComplete encGraph planarSimpleDirHamiltonian.yes :=
  ⟨planarSimpleHamiltonian_yes_mem_NP false,
    planarDirHamiltonian_npHard.npHard_of_subset (fun _ h => h) planarSimpleDirHamiltonian.disjoint⟩

/-- The language of simple planar graphs of maximum degree three with a Hamiltonian cycle
is NP-complete under the ordinary listed-graph encoding. -/
theorem planarUndirHamiltonian_yes_npComplete :
    NPComplete encGraph planarSimpleUndirHamiltonian.yes :=
  ⟨planarSimpleHamiltonian_yes_mem_NP true,
    planarUndirHamiltonian_npHard.npHard_of_subset (fun _ h => h)
      planarSimpleUndirHamiltonian.disjoint⟩

end Cslib.Complexity.Plesnik
