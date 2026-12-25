/-
Copyright (c) 2026 Olivia Daniels, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Parameterized.VertexCover.CrownKernel
import CslibFrontier.Computability.Complexity.Parameterized.VertexCover.NemhauserTrotter
import CslibFrontier.Computability.Complexity.Parameterized.VertexCover.Locality
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership -- shake: keep

/-! Worked Vertex Cover tests: maximal-matching 2-approximation, crown decompositions, Buss
polynomial kernel, crown `3k`-vertex kernel, Nemhauser–Trotter `2k`-vertex kernel, and local AC⁰
boundaries. -/

set_option linter.privateModule false

namespace CslibFrontierTests.VertexCover

section Approximation

open Cslib.Complexity Cslib.Complexity.VertexCover Cslib.Algorithms.Lean.VertexCover
open Turing.MultiTapeTM

private def path4 : Graph := ⟨[0, 1, 2, 3], [(0, 1), (1, 2), (2, 3)]⟩
private def star3 : Graph := ⟨[0, 1, 2, 3], [(0, 1), (0, 2), (0, 3)]⟩

example : greedyMatching path4.edges = [(0, 1), (2, 3)] ∧
    approxCover path4 = [0, 1, 2, 3] ∧ approxCover star3 = [0, 1] ∧
    matchingCover [(1, 1), (1, 2), (2, 1), (1, 2), (3, 3)] = [1, 2] ∧
    approxCover ⟨[0, 1, 2], [(2, 2), (0, 5)]⟩ = [] ∧
    approxCover ⟨[0, 1, 2], [(0, 5), (0, 1)]⟩ = [0, 1] ∧
    approxCover ⟨[], []⟩ = [] := by decide +kernel

private theorem path4_mem : (⟨path4, 2⟩ : VertexCoverInstance) ∈ VertexCover := by
  refine mem_VertexCover_iff.2 ⟨{1, 2}, by decide +kernel, ?_, rfl⟩
  intro u hu v hv huv
  simp only [Graph.toSimpleGraph, SimpleGraph.fromRel_adj, path4, List.mem_cons,
    List.not_mem_nil, Prod.mk.injEq, or_false] at hu hv huv
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

private theorem star3_mem : (⟨star3, 1⟩ : VertexCoverInstance) ∈ VertexCover := by
  refine mem_VertexCover_iff.2 ⟨{0}, by decide +kernel, ?_, rfl⟩
  intro u hu v hv huv
  simp only [Graph.toSimpleGraph, SimpleGraph.fromRel_adj, star3, List.mem_cons,
    List.not_mem_nil, Prod.mk.injEq, or_false] at hu hv huv
  simp only [Finset.mem_singleton]
  omega

example : path4.vertexCoverNum = 2 ∧ (approxCover path4).length = 2 * path4.vertexCoverNum ∧
    star3.vertexCoverNum = 1 ∧ (approxCover star3).length = 2 * star3.vertexCoverNum := by
  have h1 : path4.vertexCoverNum ≤ 2 := Graph.vertexCoverNum_le_of_mem_VertexCover path4_mem
  have h2 := length_approxCover_le_two_mul_vertexCoverNum path4
  have h3 : (approxCover path4).length = 4 := by decide +kernel
  have h4 : star3.vertexCoverNum ≤ 1 := Graph.vertexCoverNum_le_of_mem_VertexCover star3_mem
  have h5 := length_approxCover_le_two_mul_vertexCoverNum star3
  have h6 : (approxCover star3).length = 2 := by decide +kernel
  omega

example : ComputableInPolyTime (fun G => decide (0 ∈ approxCover G)) encGraph encBool := by
  fun_prop

end Approximation

section Crown

open SimpleGraph Cslib.ForMathlib.SimpleGraph

private def star : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ (u = 0 ∨ v = 0)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance : DecidableRel star.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ (u = 0 ∨ v = 0)))

private def twoEdges : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ u / 2 = v / 2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance : DecidableRel twoEdges.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ u / 2 = v / 2))

example : IsCrown star {1, 2, 3} {0} ∧ ¬ IsCrown star {0} {1, 2, 3} ∧
    ¬ IsCrown star {1} ∅ ∧ ¬ IsCrown star {0, 1} {0, 1, 2, 3} ∧
    IsCrown twoEdges {0} {1} ∧ IsCrown twoEdges {0, 2} {1, 3} ∧
    ¬ IsCrown twoEdges {0, 1} {0, 1} := by decide

private theorem star_vertexCoverNum : star.vertexCoverNum = 1 := by
  have h : IsCrown star {1, 2, 3} {0} := by decide
  have hall : ∀ v : Fin 4, v ∈ ({1, 2, 3} : Finset (Fin 4)) ∪ {0} := by decide
  have : IsEmpty ↥((↑({1, 2, 3} : Finset (Fin 4)) ∪ ↑({0} : Finset (Fin 4)) : Set (Fin 4))ᶜ) :=
    ⟨fun ⟨v, hv⟩ => hv (by rw [← Finset.coe_union, Finset.mem_coe]; exact hall v)⟩
  rw [h.vertexCoverNum_eq, vertexCoverNum_of_subsingleton, Finset.card_singleton, zero_add,
    Nat.cast_one]

example : ∃ C H : Finset (Fin 4), C.Nonempty ∧ H.Nonempty ∧ IsCrown star C H := by
  have hadj : ∀ v : Fin 4, star.Adj v (if v = 0 then 1 else 0) := by decide
  rcases exists_isMatchingInto_or_exists_isCrown_of_forall_exists_adj (G := star) (k := 1)
      (fun v => ⟨_, hadj v⟩) (by decide) with ⟨A, B, m, hAB, hm, hA⟩ | h
  · have := hm.card_le_vertexCoverNum hAB
    rw [star_vertexCoverNum] at this
    have h1 : A.card ≤ 1 := by exact_mod_cast this
    omega
  · exact h

example {S : Finset (Fin 3)} (hS : (⊤ : SimpleGraph (Fin 3)).IsVertexCover S) : 2 ≤ S.card := by
  have htri : ∀ C H : Finset (Fin 3), IsCrown (⊤ : SimpleGraph (Fin 3)) C H → C = ∅ := by decide
  have := card_le_two_mul_card_of_forall_isCrown_eq_empty htri hS
  rw [Fintype.card_fin] at this
  omega

end Crown

section BussKernel

open Cslib.Complexity Cslib.Complexity.VertexCover Cslib.Complexity.VertexCover.Buss
open Turing.MultiTapeTM

private def sampleGraph : Graph :=
  ⟨[10, 20, 30, 40, 50], [(10, 20), (10, 30), (10, 40), (20, 30)]⟩
private def starGraph : Graph := ⟨[10, 20, 30, 40], [(10, 20), (10, 30), (10, 40)]⟩
private def twoStars : Graph := ⟨[0, 1, 2, 3, 4, 5], [(0, 1), (0, 2), (3, 4), (3, 5)]⟩
private def threeEdges : Graph := ⟨[0, 1, 2, 3, 4, 5], [(0, 1), (2, 3), (4, 5)]⟩

example :
    high ⟨sampleGraph, 2⟩ = [10] ∧ low ⟨sampleGraph, 2⟩ = [20, 30, 40, 50] ∧
    active ⟨sampleGraph, 2⟩ = [20, 30] ∧ param ⟨sampleGraph, 2⟩ = 1 ∧
    numVertices ⟨sampleGraph, 2⟩ = 3 ∧
    bussKernel ⟨sampleGraph, 2⟩ = ⟨⟨[0, 1, 2], [(0, 1), (1, 0)]⟩, 1⟩ ∧
    active ⟨starGraph, 2⟩ = [] ∧ bussKernel ⟨starGraph, 2⟩ = ⟨⟨[0], []⟩, 1⟩ ∧
    high ⟨twoStars, 1⟩ = [0, 3] ∧ accept ⟨twoStars, 1⟩ = false ∧
    bussKernel ⟨twoStars, 1⟩ = noInstance ∧
    high ⟨threeEdges, 1⟩ = [] ∧ (active ⟨threeEdges, 1⟩).length = 6 ∧
    accept ⟨threeEdges, 1⟩ = false ∧ bussKernel ⟨threeEdges, 1⟩ = noInstance ∧
    bussKernel ⟨starGraph, 5⟩ = noInstance := by decide

example :
    (⟨sampleGraph, 2⟩ : VertexCoverInstance) ∈ VertexCover ∧
    bussKernel ⟨sampleGraph, 2⟩ ∈ VertexCover ∧
    (⟨starGraph, 2⟩ : VertexCoverInstance) ∈ VertexCover ∧
    bussKernel ⟨starGraph, 2⟩ ∈ VertexCover ∧
    (⟨twoStars, 1⟩ : VertexCoverInstance) ∉ VertexCover ∧
    (⟨threeEdges, 1⟩ : VertexCoverInstance) ∉ VertexCover := by
  refine ⟨(search_eq_true_iff _).mp (by decide),
    (bussKernel_mem_iff _).mpr ((search_eq_true_iff _).mp (by decide)),
    (search_eq_true_iff _).mp (by decide),
    (bussKernel_mem_iff _).mpr ((search_eq_true_iff _).mp (by decide)),
    ?_, ?_⟩ <;> rw [← bussKernel_mem_iff] <;> exact noInstance_notMem

example {γ : Type} {enc : γ ↪ List Bool} {x : γ → VertexCoverInstance} {G : γ → Graph} {v : γ → ℕ}
    (hx : ComputableInPolyTime x enc encVertexCoverInstance)
    (hG : ComputableInPolyTime G enc encGraph) (hv : ComputableInPolyTime v enc encNat) :
    ComputableInPolyTime (fun c => high (x c)) enc (encList encNat) ∧
      ComputableInPolyTime (fun c => degree (G c) (v c)) enc encUnary := by
  refine ⟨?_, ?_⟩ <;> fun_prop

end BussKernel

section CrownKernel

open Cslib.Complexity Cslib.Complexity.VertexCover
open Turing.MultiTapeTM

/-- Four-vertex path with the middle edge listed first, so the greedy matching has size `1` while
the bipartite matching between unmatched and matched vertices has size `2`. -/
private def path4Mid : Graph := ⟨[0, 1, 2, 3], [(1, 2), (0, 1), (2, 3)]⟩

/-- Disjoint union of a triangle `{10, 20, 30}` and a 3-leaf star centered at `40` (`7 > 3 * 2`
vertices). -/
private def triPlusStar : Graph :=
  ⟨[10, 20, 30, 40, 50, 60, 70],
    [(10, 20), (20, 30), (10, 30), (40, 50), (40, 60), (40, 70)]⟩

/-- One edge plus two isolated vertices, with a duplicate vertex, a self-loop, a reversed duplicate
edge, and an edge to an undeclared vertex (`4 > 3 * 1` distinct declared vertices). -/
private def messyEdge : Graph :=
  ⟨[10, 10, 20, 30, 40], [(10, 10), (10, 99), (10, 20), (20, 10)]⟩

example :
    findCrown ⟨[], []⟩ = ⟨[], [], []⟩ ∧
    findCrown ⟨[5, 9], []⟩ = ⟨[5, 9], [], []⟩ ∧
    findCrown starGraph = ⟨[30, 40], [10], [(10, 20)]⟩ ∧
    findCrown path4Mid = ⟨[], [], [(0, 1), (3, 2)]⟩ := by decide +kernel

example :
    crownKernel ⟨⟨[], []⟩, 0⟩ = ⟨⟨[], []⟩, 0⟩ ∧
    crownKernel ⟨⟨[], []⟩, 1⟩ = Buss.noInstance ∧
    crownKernel ⟨⟨[5, 9], []⟩, 0⟩ = ⟨⟨[], []⟩, 0⟩ ∧
    crownKernel ⟨⟨[10, 20, 30, 40], []⟩, 1⟩ = ⟨⟨[], []⟩, 0⟩ ∧
    crownKernel ⟨⟨[0, 1], [(0, 1)]⟩, 0⟩ = Buss.noInstance ∧
    crownKernel ⟨⟨[10, 20], [(10, 20)]⟩, 2⟩ = ⟨⟨[], []⟩, 0⟩ ∧
    crownKernel ⟨starGraph, 1⟩ = ⟨⟨[], []⟩, 0⟩ ∧
    crownKernel ⟨starGraph, 5⟩ = Buss.noInstance ∧
    crownKernel ⟨path4Mid, 1⟩ = Buss.noInstance ∧
    crownKernel ⟨messyEdge, 1⟩ = ⟨⟨[0, 1], [(0, 1)]⟩, 1⟩ := by decide +kernel

example :
    crownKernel ⟨triPlusStar, 2⟩ = ⟨⟨[0, 1, 2], [(0, 1), (0, 2), (1, 2)]⟩, 1⟩ ∧
    crownKernel ⟨twoStars, 1⟩ = Buss.noInstance := by decide +kernel

example :
    (⟨starGraph, 1⟩ : VertexCoverInstance) ∈ VertexCover ∧
    (⟨messyEdge, 1⟩ : VertexCoverInstance) ∈ VertexCover ∧
    (⟨path4Mid, 1⟩ : VertexCoverInstance) ∉ VertexCover ∧
    (⟨triPlusStar, 2⟩ : VertexCoverInstance) ∉ VertexCover ∧
    (crownKernel ⟨triPlusStar, 2⟩).graph.vertices.length ≤ 3 * (crownKernel ⟨triPlusStar, 2⟩).k ∧
    (encVertexCoverInstance (crownKernel ⟨triPlusStar, 2⟩)).length ≤
      128 * (2 + 1) ^ 2 * (Nat.log2 (2 + 1) + 1) := by
  refine ⟨(crownKernel_mem_iff _).mp ?_, (crownKernel_mem_iff _).mp ?_,
    ?_, ?_, length_crownKernel_vertices_le_k _, length_encode_crownKernel_le _⟩
  · exact (search_eq_true_iff _).mp (by decide +kernel)
  · exact (search_eq_true_iff _).mp (by decide +kernel)
  · rw [← crownKernel_mem_iff, show crownKernel ⟨path4Mid, 1⟩ = Buss.noInstance by decide +kernel]
    exact Buss.noInstance_notMem
  · rw [← crownKernel_mem_iff,
      show crownKernel ⟨triPlusStar, 2⟩ = ⟨⟨[0, 1, 2], [(0, 1), (0, 2), (1, 2)]⟩, 1⟩ by
        decide +kernel, ← search_eq_true_iff]
    decide

example {γ : Type} {enc : γ ↪ List Bool} {x : γ → VertexCoverInstance} {G : γ → Graph}
    (hx : ComputableInPolyTime x enc encVertexCoverInstance)
    (hG : ComputableInPolyTime G enc encGraph) :
    ComputableInPolyTime (fun c => findCrown (G c)) enc Crown.encWitness ∧
      ComputableInPolyTime (fun c => crownKernel (x c)) enc encVertexCoverInstance := by
  refine ⟨?_, ?_⟩ <;> fun_prop

end CrownKernel

section NemhauserTrotter

open Cslib.Complexity Cslib.Complexity.VertexCover
open Turing.MultiTapeTM

/-- Odd 5-cycle `C₅`: half-integral LP optimum puts every vertex in `half`. -/
private def cycle5 : Graph :=
  ⟨[0, 1, 2, 3, 4], [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]⟩

/-- Four-leaf star `K_{1,4}` centered at `10`. -/
private def star4 : Graph :=
  ⟨[10, 20, 30, 40, 50], [(10, 20), (10, 30), (10, 40), (10, 50)]⟩

/-- Graph with only self-loops (ignored by `Graph.induced` and `VertexCover`). -/
private def loopOnly : Graph := ⟨[0, 1], [(0, 0), (1, 1)]⟩

/-- Triangle plus two-leaf star (6 vertices): `half` is the triangle, `one` is `40`. -/
private def triPlusP3 : Graph :=
  ⟨[10, 20, 30, 40, 50, 60], [(10, 20), (20, 30), (10, 30), (40, 50), (40, 60)]⟩

example :
    nemhauserTrotter ⟨[], []⟩ = ⟨[], [], []⟩ ∧
    nemhauserTrotter loopOnly = ⟨[0, 1], [], []⟩ ∧
    nemhauserTrotter cycle5 = ⟨[], [0, 1, 2, 3, 4], []⟩ ∧
    nemhauserTrotter star4 = ⟨[20, 30, 40, 50], [], [10]⟩ ∧
    nemhauserTrotter messyEdge = ⟨[30, 40], [10, 20], []⟩ ∧
    nemhauserTrotter triPlusP3 = ⟨[50, 60], [10, 20, 30], [40]⟩ := by decide +kernel

example :
    nemhauserTrotterKernel ⟨⟨[], []⟩, 0⟩ = ⟨⟨[], []⟩, 0⟩ ∧
    nemhauserTrotterKernel ⟨⟨[], []⟩, 1⟩ = Buss.noInstance ∧
    nemhauserTrotterKernel ⟨loopOnly, 0⟩ = ⟨⟨[], []⟩, 0⟩ ∧
    nemhauserTrotterKernel ⟨loopOnly, 2⟩ = ⟨⟨[], []⟩, 0⟩ ∧
    nemhauserTrotterKernel ⟨loopOnly, 3⟩ = Buss.noInstance ∧
    nemhauserTrotterKernel ⟨star4, 0⟩ = Buss.noInstance ∧
    nemhauserTrotterKernel ⟨star4, 1⟩ = ⟨⟨[], []⟩, 0⟩ ∧
    nemhauserTrotterKernel ⟨star4, 2⟩ = ⟨⟨[], []⟩, 0⟩ ∧
    nemhauserTrotterKernel ⟨star4, 6⟩ = Buss.noInstance ∧
    nemhauserTrotterKernel ⟨messyEdge, 0⟩ = Buss.noInstance ∧
    nemhauserTrotterKernel ⟨messyEdge, 1⟩ = ⟨⟨[0, 1], [(0, 1)]⟩, 1⟩ := by decide +kernel

example :
    nemhauserTrotterKernel ⟨cycle5, 2⟩ = Buss.noInstance ∧
    nemhauserTrotterKernel ⟨cycle5, 3⟩ =
      ⟨⟨[0, 1, 2, 3, 4], [(0, 1), (1, 2), (2, 3), (0, 4), (3, 4)]⟩, 3⟩ ∧
    nemhauserTrotterKernel ⟨cycle5, 5⟩ = ⟨⟨[], []⟩, 0⟩ ∧
    nemhauserTrotterKernel ⟨cycle5, 6⟩ = Buss.noInstance ∧
    nemhauserTrotterKernel ⟨triPlusP3, 2⟩ = Buss.noInstance ∧
    nemhauserTrotterKernel ⟨triPlusP3, 3⟩ =
      ⟨⟨[0, 1, 2], [(0, 1), (0, 2), (1, 2)]⟩, 2⟩ := by decide +kernel

example :
    (⟨star4, 1⟩ : VertexCoverInstance) ∈ VertexCover ∧
    (⟨loopOnly, 0⟩ : VertexCoverInstance) ∈ VertexCover ∧
    (⟨cycle5, 2⟩ : VertexCoverInstance) ∉ VertexCover ∧
    (⟨cycle5, 3⟩ : VertexCoverInstance) ∈ VertexCover ∧
    (⟨triPlusP3, 2⟩ : VertexCoverInstance) ∉ VertexCover ∧
    (nemhauserTrotterKernel ⟨cycle5, 3⟩).graph.vertices.length ≤
      2 * (nemhauserTrotterKernel ⟨cycle5, 3⟩).k ∧
    (nemhauserTrotterKernel ⟨cycle5, 3⟩).graph.edges.length ≤ 3 * (2 * 3 - 1) ∧
    (encVertexCoverInstance (nemhauserTrotterKernel ⟨cycle5, 3⟩)).length ≤
      64 * (3 + 1) ^ 2 * (Nat.log2 (3 + 1) + 1) := by
  have hK := isKernelization_nemhauserTrotterKernel
  refine ⟨(nemhauserTrotterKernel_mem_iff _).mp ?_, (nemhauserTrotterKernel_mem_iff _).mp ?_,
    ?_, (hK.mem_iff _).mp ?_, ?_, length_nemhauserTrotterKernel_vertices_le_k _,
    length_nemhauserTrotterKernel_edges_le _, hK.length_le _⟩
  · exact (search_eq_true_iff _).mp (by decide +kernel)
  · exact (search_eq_true_iff _).mp (by decide +kernel)
  · rw [← nemhauserTrotterKernel_mem_iff,
      show nemhauserTrotterKernel ⟨cycle5, 2⟩ = Buss.noInstance by decide +kernel]
    exact Buss.noInstance_notMem
  · exact (search_eq_true_iff _).mp (by decide +kernel)
  · rw [← nemhauserTrotterKernel_mem_iff,
      show nemhauserTrotterKernel ⟨triPlusP3, 2⟩ = Buss.noInstance by decide +kernel]
    exact Buss.noInstance_notMem

example : 3 ≤ cycle5.vertexCoverNum := by
  obtain ⟨S, -, hScov, hScard, -, -⟩ := exists_minCover_nemhauserTrotter cycle5
  have hhalf := length_nemhauserTrotter_half_le_two_mul_card cycle5 fun u hu v hv hadj =>
    hScov u (mem_vertices_of_mem_nemhauserTrotter_half hu)
      v (mem_vertices_of_mem_nemhauserTrotter_half hv) hadj
  have h5 : (nemhauserTrotter cycle5).half.length = 5 := by decide +kernel
  omega

example {γ : Type} {enc : γ ↪ List Bool} {x : γ → VertexCoverInstance} {G : γ → Graph}
    (hx : ComputableInPolyTime x enc encVertexCoverInstance)
    (hG : ComputableInPolyTime G enc encGraph) :
    ComputableInPolyTime (fun c => nemhauserTrotter (G c)) enc NemhauserTrotter.encPartition ∧
      ComputableInPolyTime (fun c => nemhauserTrotterKernel (x c)) enc encVertexCoverInstance := by
  refine ⟨?_, ?_⟩ <;> fun_prop

end NemhauserTrotter

section Locality

open Cslib.Complexity.VertexCover Cslib.BitString.Graph

example : Nat.sqrt (2 * (1048576 * 1048575 / 2)) + 1 = 1048576 ∧
    Nat.log 2 1048576 ^ 8 < 1048576 * 1048575 / 2 := by
  refine ⟨?_, ?_⟩
  · rw [show 2 * (1048576 * 1048575 / 2) = 1048575 * 1048575 + 1048575 by norm_num,
      Nat.sqrt_add_eq 1048575 (by omega)]
  · rw [show Nat.log 2 1048576 = 20 from Nat.log_pow one_lt_two 20]
    norm_num

example : (List.ofFn (fun _ : Fin (edgeCount 3) => true) ∉ edgeWords fun _ => 1) ∧
    List.ofFn (fun _ : Fin (edgeCount 3) => true) ∈ edgeWords fun _ => 2 := by
  rw [ofFn_mem_edgeWords_iff, ofFn_mem_edgeWords_iff, graph_true]
  refine ⟨?_, ⟨{0, 1}, by decide, fun u v huv => ?_⟩⟩
  · rintro ⟨S, hS, hc⟩
    have h : ∀ T : Finset (Fin 3), T.card ≤ 1 → ¬∀ u v : Fin 3, u ≠ v → u ∈ T ∨ v ∈ T := by decide
    exact h S hS fun u v huv => hc huv
  · have h : ∀ T ∈ [({0, 1} : Finset (Fin 3))], ∀ u v : Fin 3, u ≠ v → u ∈ T ∨ v ∈ T := by decide
    exact h _ (List.mem_singleton_self _) u v huv

end Locality

end CslibFrontierTests.VertexCover
