/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.NatCodec
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian
public import Mathlib.Data.Set.Card
import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Directed
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryPair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Foundations.Data.List.Finset
import CslibFrontier.Tactic.PolyTime

/-!
# Counting simple directed cycles: #CYCLE

`SharpCycle G` is the number of simple directed cycles of a graph `G` (`Cslib.Complexity.Graph`),
read as a directed graph through its arcs `(u, v) ∈ G.edges` exactly as `DirHamCycle` reads it.
A simple cycle is a `Cycle ℕ`, a list up to rotation, that is nonempty, has no repeated vertices,
contains only declared vertices, and whose consecutive vertices, read cyclically, are joined by
arcs (`Cslib.Complexity.Graph.IsSimpleCycle`). In particular a self-loop is a cycle of length one.

[Arora and Barak, Theorem 9.4][AroraBarak07] (web draft of 2007-01-08, §9.1, printed p. 173 /
PDF p. 189) shows that computing `#CYCLE` is as hard as deciding whether a digraph has a
Hamiltonian cycle. The reduction (`Cslib.Complexity.SharpCycle.reduce`)
replaces every arc `(u, v)` by a gadget of `m` layers of two nodes, complete between consecutive
layers, from `u` to `v`. It has `2 ^ m` paths from `u` to `v`. A simple cycle of the gadget graph
is a simple cycle of `G` with a path chosen through the gadget of each of its arcs, so a cycle of
length `k` of `G` gives `2 ^ (m * k)` cycles. With `n` distinct vertices and
`m = n * n + n + 3`, `G` has fewer than `2 ^ m` simple cycles, so a Hamiltonian cycle alone gives
`2 ^ (m * n)` cycles and without one the total stays below `2 ^ (m * n)`
(`Cslib.Complexity.SharpCycle.mem_DirHamCycle_iff`). The draft takes `m = n log n + 1`; any
polynomial `m` with `2 ^ m` above the number of cycles of `G` works. The extra two layers
give a factor-four gap, which also rules out a polynomial-time factor-two approximation
(Chapter 9, Exercise 5, printed p. 185 / PDF p. 201).

The original vertex `v` becomes `2 * v` (`Cslib.Complexity.SharpCycle.origNode`) and the gadget
nodes are odd (`Cslib.Complexity.SharpCycle.gadgetNode`), so the two kinds never collide. Every
simple cycle of the gadget graph passes through an original vertex, since the layer index grows
along arcs between gadget nodes. Starting there, it decomposes into arcs of `G` and their gadget
paths, and the arcs form a simple cycle of `G`. Conversely, every simple cycle of `G` and every
choice of bits gives a simple cycle of the gadget graph, and different bits give different cycles.

`FP` for a natural-valued function is read as polynomial-time computability with binary output
(`ComputableInPolyTime SharpCycle encGraph encNat`), with graphs in the encoding `encGraph` of
`DirHamCycle`.

## Main definitions

* `Cslib.Complexity.Graph.IsSimpleCycle`: simple directed cycles.
* `Cslib.Complexity.SharpCycle`: the number of simple directed cycles.
* `Cslib.Complexity.SharpCycle.nodeCodec`, `Cslib.Complexity.SharpCycle.gadgetGraph`,
  `Cslib.Complexity.SharpCycle.layers`, `Cslib.Complexity.SharpCycle.reduce`: the gadget graph with
  `n * n + n + 3` layers.

## Main results

* `Cslib.Complexity.SharpCycle.finite_setOf_isSimpleCycle`: a graph has finitely many simple
  cycles.
* `Cslib.Complexity.SharpCycle.two_pow_le_of_mem_DirHamCycle`,
  `Cslib.Complexity.SharpCycle.four_mul_lt_two_pow_of_notMem_DirHamCycle`: the counting
  inequalities.
* `Cslib.Complexity.SharpCycle.mem_DirHamCycle_iff`:
  `G ∈ DirHamCycle ↔ 2 ^ (m * n) ≤ SharpCycle (reduce G)`.
* `Cslib.Complexity.SharpCycle.computableInPolyTime_reduce`: the gadget graph is computable in
  polynomial time.
* `Cslib.Complexity.SharpCycle.DirHamCycle_mem_P`: if `SharpCycle` is computable in polynomial
  time with binary output, then `DirHamCycle ∈ P encGraph`.
* `Cslib.Complexity.P_eq_NP_of_computableInPolyTime_SharpCycle`: **Theorem 9.4**, if `SharpCycle`
  is computable in polynomial time with binary output (`#CYCLE ∈ FP`), then `P = NP`.
* `Cslib.Complexity.P_eq_NP_of_polyTime_approx_SharpCycle`: **Chapter 9, Exercise 5**,
  a polynomial-time factor-two approximation also implies `P = NP`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, web draft of
  2007-01-08][AroraBarak07]
-/

@[expose] public section

namespace Cslib.Complexity

namespace Graph

/-- `c` is a simple directed cycle of `G`: a nonempty cycle without repeated vertices, of declared
vertices, whose consecutive vertices, read cyclically, are joined by arcs. -/
def IsSimpleCycle (G : Graph) (c : Cycle ℕ) : Prop :=
  c ≠ Cycle.nil ∧ c.Nodup ∧ (∀ v ∈ c, v ∈ G.vertices) ∧ c.Chain fun u v => (u, v) ∈ G.edges

theorem isSimpleCycle_coe {G : Graph} {p : List ℕ} :
    G.IsSimpleCycle (p : Cycle ℕ) ↔ p ≠ [] ∧ p.Nodup ∧ (∀ v ∈ p, v ∈ G.vertices) ∧
      (p : Cycle ℕ).Chain fun u v => (u, v) ∈ G.edges := by
  simp only [IsSimpleCycle, ne_eq, Cycle.coe_eq_nil, Cycle.nodup_coe_iff, Cycle.mem_coe_iff]

end Graph

/-- **#CYCLE** [Arora and Barak, Theorem 9.4][AroraBarak07]: the number of simple directed cycles
of `G`. -/
noncomputable def SharpCycle (G : Graph) : ℕ := {c : Cycle ℕ | G.IsSimpleCycle c}.ncard

namespace SharpCycle

/-! ### Finitely many cycles -/

/-- The lists of distinct elements of `l`, possibly with repetitions in the enumeration. -/
private def nodupLists (l : List ℕ) : List (List ℕ) := l.sublists.flatMap List.permutations

private theorem mem_nodupLists {l p : List ℕ} (hp : p.Nodup) (h : ∀ v ∈ p, v ∈ l) :
    p ∈ nodupLists l := by
  obtain ⟨t, hpt, ht⟩ := hp.subperm h
  exact List.mem_flatMap.2 ⟨t, List.mem_sublists.2 ht, List.mem_permutations.2 hpt.symm⟩

private theorem length_nodupLists_le (l : List ℕ) :
    (nodupLists l).length ≤ 2 ^ l.length * l.length.factorial := by
  rw [nodupLists, List.length_flatMap, ← List.length_sublists]
  simpa using List.sum_le_length_nsmul (l.sublists.map fun a => a.permutations.length)
    l.length.factorial fun _ hx => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
      simpa [List.length_permutations] using Nat.factorial_le (List.mem_sublists.1 hs).length_le

/-- A graph has finitely many simple cycles. -/
theorem finite_setOf_isSimpleCycle (G : Graph) : {c : Cycle ℕ | G.IsSimpleCycle c}.Finite :=
  ((nodupLists G.distinctVertices).finite_toSet.image fun p : List ℕ => (p : Cycle ℕ)).subset
    fun c => Quotient.inductionOn c fun p hc =>
      let ⟨_, hnd, hv, _⟩ := Graph.isSimpleCycle_coe.1 hc
      ⟨p, mem_nodupLists hnd fun v h => Graph.mem_distinctVertices.2 (hv v h), rfl⟩

/-! ### The gadget graph -/

/-- Codec partitioning the nodes of `gadgetGraph` into original vertices (`.inl v`) and
arc-gadget layer nodes (`.inr ((u, v), if b then .inr j else .inl j)`). -/
def nodeCodec : NatCodec (ℕ ⊕ ((ℕ × ℕ) × (ℕ ⊕ ℕ))) :=
  NatCodec.nat.sum ((NatCodec.nat.pair .nat).pair (NatCodec.nat.sum .nat))

/-- The node of the original vertex `v` in the gadget graph. -/
def origNode (v : ℕ) : ℕ :=
  nodeCodec (.inl v)

/-- Node `b` of layer `j` of the gadget of the arc `(u, v)`. -/
def gadgetNode (u v j : ℕ) (b : Bool) : ℕ :=
  nodeCodec (.inr ((u, v), if b then .inr j else .inl j))

/-- The `2 * m` nodes of the gadget of the arc `e`. -/
def gadgetVertices (m : ℕ) (e : ℕ × ℕ) : List ℕ :=
  (List.range m).flatMap fun j => [gadgetNode e.1 e.2 j false, gadgetNode e.1 e.2 j true]

/-- The arcs of the gadget of the arc `e`: from `e.1` to both nodes of the first layer, from both
nodes of each layer to both nodes of the next, and from both nodes of the last layer to `e.2`. -/
def gadgetArcs (m : ℕ) (e : ℕ × ℕ) : List (ℕ × ℕ) :=
  [false, true].flatMap fun b =>
    (origNode e.1, gadgetNode e.1 e.2 0 b) :: (gadgetNode e.1 e.2 (m - 1) b, origNode e.2) ::
      (List.range (m - 1)).flatMap fun j =>
        [(gadgetNode e.1 e.2 j b, gadgetNode e.1 e.2 (j + 1) false),
          (gadgetNode e.1 e.2 j b, gadgetNode e.1 e.2 (j + 1) true)]

/-- The gadget graph of `G` with `m` layers: the original vertices and a gadget for every arc. -/
def gadgetGraph (m : ℕ) (G : Graph) : Graph :=
  ⟨G.vertices.map origNode ++ G.edges.flatMap (gadgetVertices m),
    G.edges.flatMap (gadgetArcs m)⟩

/-- The number of layers of the reduction, for `n` distinct vertices: `n * n + n + 3`. -/
def layers (G : Graph) : ℕ := G.distinctVertices.length * G.distinctVertices.length +
  G.distinctVertices.length + 3

/-- The reduction from `DirHamCycle` to `#CYCLE` [Arora and Barak, Theorem 9.4][AroraBarak07]. -/
def reduce (G : Graph) : Graph := gadgetGraph (layers G) G

/-! ### Nodes and arcs of the gadget graph -/

theorem origNode_injective : Function.Injective origNode :=
  fun _ _ h => Sum.inl.inj (nodeCodec.injective h)

theorem origNode_ne_gadgetNode (a u v j : ℕ) (b : Bool) : origNode a ≠ gadgetNode u v j b :=
  NatCodec.sum_inl_ne_inr _ _ _ _

theorem gadgetNode_inj {u v j u' v' j' : ℕ} {b b' : Bool} :
    gadgetNode u v j b = gadgetNode u' v' j' b' ↔ u = u' ∧ v = v' ∧ j = j' ∧ b = b' := by
  simp only [gadgetNode, nodeCodec.apply_eq_iff, Sum.inr.injEq, Prod.mk.injEq]
  cases b <;> cases b' <;> simp [and_assoc]

variable {m : ℕ} {G : Graph}

theorem mem_gadgetArcs {u v x y : ℕ} :
    (x, y) ∈ gadgetArcs m (u, v) ↔ (∃ b, x = origNode u ∧ y = gadgetNode u v 0 b) ∨
      (∃ j b b', j + 1 < m ∧ x = gadgetNode u v j b ∧ y = gadgetNode u v (j + 1) b') ∨
      (∃ b, x = gadgetNode u v (m - 1) b ∧ y = origNode v) := by
  simp only [gadgetArcs, List.mem_flatMap, List.mem_cons, List.mem_range, Prod.mk.injEq,
    List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, Bool.exists_bool]
  grind

theorem mem_edges_gadgetGraph {x y : ℕ} :
    (x, y) ∈ (gadgetGraph m G).edges ↔ ∃ e ∈ G.edges, (x, y) ∈ gadgetArcs m e := by
  simp [gadgetGraph]

theorem origNode_mem_vertices_gadgetGraph {v : ℕ} :
    origNode v ∈ (gadgetGraph m G).vertices ↔ v ∈ G.vertices := by
  simp [gadgetGraph, gadgetVertices, origNode_injective.eq_iff, origNode_ne_gadgetNode]

theorem gadgetNode_mem_vertices_gadgetGraph {u v j : ℕ} {b : Bool} (huv : (u, v) ∈ G.edges)
    (hj : j < m) : gadgetNode u v j b ∈ (gadgetGraph m G).vertices := by
  simp only [gadgetGraph, List.mem_append, List.mem_flatMap, gadgetVertices, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false]
  exact .inr ⟨(u, v), huv, j, hj, by cases b <;> simp⟩

/-- The arcs leaving an original vertex enter the first layer of a gadget. -/
theorem eq_gadgetNode_of_origNode {u y : ℕ} (h : (origNode u, y) ∈ (gadgetGraph m G).edges) :
    ∃ v b, (u, v) ∈ G.edges ∧ y = gadgetNode u v 0 b := by
  simp only [mem_edges_gadgetGraph, mem_gadgetArcs, origNode_injective.eq_iff,
    origNode_ne_gadgetNode, false_and, and_false, exists_false, or_false, Prod.exists] at h
  obtain ⟨_, v, he, b, rfl, rfl⟩ := h
  exact ⟨v, b, he, rfl⟩

/-- The arcs leaving layer `j` of a gadget enter the next layer, or the end of the arc after the
last layer. -/
theorem of_gadgetNode {u v j y : ℕ} {b : Bool}
    (h : (gadgetNode u v j b, y) ∈ (gadgetGraph m G).edges) :
    (u, v) ∈ G.edges ∧ ((j + 1 < m ∧ ∃ b', y = gadgetNode u v (j + 1) b') ∨
      (j = m - 1 ∧ y = origNode v)) := by
  simp only [mem_edges_gadgetGraph, mem_gadgetArcs, (origNode_ne_gadgetNode _ _ _ _ _).symm,
    gadgetNode_inj, false_and, exists_false, false_or, Prod.exists] at h
  obtain ⟨_, _, he, ⟨_, _, b', hj, ⟨rfl, rfl, rfl, _⟩, rfl⟩ | ⟨_, ⟨rfl, rfl, rfl, _⟩, rfl⟩⟩ := h
  · exact ⟨he, .inl ⟨hj, b', rfl⟩⟩
  · exact ⟨he, .inr ⟨rfl, rfl⟩⟩

/-! ### Walks through gadgets -/

/-- The nodes of layers `j, j + 1, …` of the gadget of `(u, v)` chosen by the bits `c`. -/
private def layerNodes (u v : ℕ) : ℕ → List Bool → List ℕ
  | _, [] => []
  | j, b :: c => gadgetNode u v j b :: layerNodes u v (j + 1) c

/-- The walk from `u` through the steps `s`: each step `(v, c)` goes from the current vertex to
`v` through the gadget nodes chosen by `c`. The final vertex is not included. -/
private def walk : ℕ → List (ℕ × List Bool) → List ℕ
  | _, [] => []
  | u, (v, c) :: s => origNode u :: (layerNodes u v 0 c ++ walk v s)

/-- The vertex reached by the steps `s` from `u`. -/
private def endpoint : ℕ → List (ℕ × List Bool) → ℕ
  | u, [] => u
  | _, (v, _) :: s => endpoint v s

@[simp] private theorem length_layerNodes (u v j : ℕ) (c : List Bool) :
    (layerNodes u v j c).length = c.length := by
  induction c generalizing j <;> simp [layerNodes, *]

private theorem mem_layerNodes {u v j x : ℕ} {c : List Bool} (h : x ∈ layerNodes u v j c) :
    ∃ i < c.length, ∃ b, x = gadgetNode u v (j + i) b := by
  induction c generalizing j with
  | nil => simp [layerNodes] at h
  | cons b c ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨0, by simp, b, rfl⟩
    · obtain ⟨i, hi, b', rfl⟩ := ih h
      exact ⟨i + 1, by simp; omega, b', by grind⟩

private theorem nodup_layerNodes (u v j : ℕ) (c : List Bool) : (layerNodes u v j c).Nodup := by
  induction c generalizing j with
  | nil => simp [layerNodes]
  | cons b c ih =>
    refine List.nodup_cons.2 ⟨fun h => ?_, ih _⟩
    obtain ⟨i, -, b', h⟩ := mem_layerNodes h
    grind [gadgetNode_inj]

private theorem layerNodes_injective {u v j : ℕ} {c c' : List Bool}
    (h : layerNodes u v j c = layerNodes u v j c') : c = c' := by
  induction c generalizing j c' with
  | nil => cases c' <;> simp_all [layerNodes]
  | cons b c ih =>
    rcases c' with _ | ⟨b', c'⟩
    · simp [layerNodes] at h
    · simp only [layerNodes, List.cons.injEq, gadgetNode_inj] at h
      exact congrArg₂ List.cons h.1.2.2.2 (ih h.2)

private theorem walk_append_endpoint (u v : ℕ) (c : List Bool) (s : List (ℕ × List Bool)) :
    walk u ((v, c) :: s) ++ [origNode (endpoint u ((v, c) :: s))] =
      origNode u :: (layerNodes u v 0 c ++ (walk v s ++ [origNode (endpoint v s)])) := by
  simp [walk, endpoint]

/-- The gadget nodes from layer `j` on, followed by the end of the arc, form a path. -/
private theorem isChain_layerNodes {u v : ℕ} (huv : (u, v) ∈ G.edges) :
    ∀ (c : List Bool) (j : ℕ), c ≠ [] → j + c.length = m →
      (layerNodes u v j c ++ [origNode v]).IsChain fun x y => (x, y) ∈ (gadgetGraph m G).edges
  | [], _, h, _ => absurd rfl h
  | [b], j, _, hj => List.isChain_pair.2 <| mem_edges_gadgetGraph.2
      ⟨(u, v), huv, mem_gadgetArcs.2 (.inr (.inr
        ⟨b, by rw [show j = m - 1 by simp at hj; omega], rfl⟩))⟩
  | b :: b' :: c, j, _, hj =>
      List.IsChain.cons_cons (mem_edges_gadgetGraph.2 ⟨(u, v), huv,
        mem_gadgetArcs.2 (.inr (.inl ⟨j, b, b', by simp at hj; omega, rfl, rfl⟩))⟩)
        (isChain_layerNodes huv (b' :: c) (j + 1) (List.cons_ne_nil _ _) (by simp at hj ⊢; omega))

/-- The walk through the steps `s`, followed by its endpoint, is a path of the gadget graph when
`s` follows arcs of `G` and every step chooses `m` bits. -/
private theorem isChain_walk (hm : 0 < m) :
    ∀ (u : ℕ) (s : List (ℕ × List Bool)), (∀ p ∈ s, p.2.length = m) →
      (u :: s.map Prod.fst).IsChain (fun x y => (x, y) ∈ G.edges) →
      (walk u s ++ [origNode (endpoint u s)]).IsChain
        fun x y => (x, y) ∈ (gadgetGraph m G).edges
  | _, [], _, _ => by simp [walk, endpoint]
  | u, (v, c) :: s, hs, hc => by
    obtain ⟨huv, hc⟩ := List.isChain_cons_cons.1 hc
    obtain ⟨b, c', rfl⟩ := List.exists_cons_of_ne_nil
      (List.ne_nil_of_length_pos (hs _ List.mem_cons_self ▸ hm))
    have ih := isChain_walk hm v s (fun p hp => hs p (List.mem_cons_of_mem _ hp)) hc
    have h1 : (origNode u :: layerNodes u v 0 (b :: c') ++ [origNode v]).IsChain
        fun x y => (x, y) ∈ (gadgetGraph m G).edges :=
      List.IsChain.cons_cons
        (mem_edges_gadgetGraph.2 ⟨(u, v), huv, mem_gadgetArcs.2 (.inl ⟨b, rfl, rfl⟩)⟩)
        (isChain_layerNodes huv (b :: c') 0 (List.cons_ne_nil _ _)
          (by simpa using hs _ List.mem_cons_self))
    cases s with
    | nil => simpa [walk_append_endpoint, walk, endpoint] using h1
    | cons p s =>
      rw [walk_append_endpoint] at ih
      rw [walk_append_endpoint, walk_append_endpoint]
      simpa using h1.append_overlap (by simpa using ih) (by simp)

/-! ### Decomposing paths of the gadget graph -/

/-- A path that enters layer `j` of the gadget of `(u, v)` and ends at an original vertex goes
through the remaining layers to `v`. -/
private theorem decompose_layers {u v : ℕ} :
    ∀ (k j : ℕ) (b : Bool) (L : List ℕ), j + k + 1 = m →
      (gadgetNode u v j b :: L).IsChain (fun x y => (x, y) ∈ (gadgetGraph m G).edges) →
      (∃ t, L.getLast? = some (origNode t)) →
      ∃ c L', c.length = k ∧ L = layerNodes u v (j + 1) c ++ origNode v :: L'
  | _, _, _, [], _, _, ⟨_, ht⟩ => by simp at ht
  | 0, j, b, y :: L, hjk, hL, _ => by
    rcases (of_gadgetNode (List.isChain_cons_cons.1 hL).1).2 with ⟨hj, -⟩ | ⟨-, rfl⟩
    · omega
    · exact ⟨[], L, rfl, by simp [layerNodes]⟩
  | k + 1, j, b, y :: L, hjk, hL, ⟨t, ht⟩ => by
    obtain ⟨hy, hL⟩ := List.isChain_cons_cons.1 hL
    rcases (of_gadgetNode hy).2 with ⟨hj, b', rfl⟩ | ⟨hj, -⟩
    · obtain ⟨c, L', hc, rfl⟩ := decompose_layers k (j + 1) b' L (by omega) hL
        ⟨t, by cases L with
          | nil => exact absurd (by simpa using ht.symm) (origNode_ne_gadgetNode _ _ _ _ _)
          | cons _ _ => simpa using ht⟩
      exact ⟨b' :: c, L', by simp [hc], by simp [layerNodes]⟩
    · omega

/-- A path of the gadget graph from an original vertex `u` to an original vertex `t` is a walk
through gadgets along a path of `G`. -/
private theorem decompose (hm : 0 < m) :
    ∀ (L : List ℕ) (u t : ℕ),
      (origNode u :: L).IsChain (fun x y => (x, y) ∈ (gadgetGraph m G).edges) →
      (origNode u :: L).getLast? = some (origNode t) →
      ∃ s : List (ℕ × List Bool), walk u s ++ [origNode (endpoint u s)] = origNode u :: L ∧
        endpoint u s = t ∧ (∀ p ∈ s, p.2.length = m) ∧
        (u :: s.map Prod.fst).IsChain fun x y => (x, y) ∈ G.edges
  | [], u, t, _, ht => by
    obtain rfl := origNode_injective (by simpa using ht)
    exact ⟨[], by simp [walk, endpoint], rfl, by simp, by simp⟩
  | y :: L, u, t, hL, ht => by
    obtain ⟨hy, hL⟩ := List.isChain_cons_cons.1 hL
    obtain ⟨v, b, huv, rfl⟩ := eq_gadgetNode_of_origNode hy
    obtain ⟨c, L', hc, hLeq⟩ := decompose_layers (m - 1) 0 b L (by omega) hL
      ⟨t, by cases L with
        | nil => exact absurd (by simpa using ht.symm) (origNode_ne_gadgetNode _ _ _ _ _)
        | cons _ _ => simpa using ht⟩
    rw [hLeq] at hL ht
    obtain ⟨s, hs, hst, hsm, hsc⟩ := decompose hm L' v t
      (List.cons_append .. ▸ hL).right_of_append
      (by rwa [← List.cons_append, ← List.cons_append,
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at ht)
    refine ⟨(v, b :: c) :: s, ?_, hst,
      fun p hp => (List.mem_cons.1 hp).elim (fun h => by simp [h, hc]; omega) (hsm p),
      List.IsChain.cons_cons huv hsc⟩
    rw [walk_append_endpoint, hs, hLeq]
    simp [layerNodes]
termination_by L => L.length
decreasing_by simp [hLeq]; omega

/-! ### Nodes of walks -/

/-- The original vertex of a node of the gadget graph. -/
private def origOf (x : ℕ) : Option ℕ :=
  match nodeCodec.decode? x with
  | some (.inl v) => some v
  | _ => none

@[simp] private theorem origOf_origNode (v : ℕ) : origOf (origNode v) = some v := by
  simp [origOf, origNode]

@[simp] private theorem origOf_gadgetNode (u v j : ℕ) (b : Bool) :
    origOf (gadgetNode u v j b) = none := by
  simp [origOf, gadgetNode]

private theorem eq_origNode_of_origOf {x v : ℕ} (h : origOf x = some v) : x = origNode v := by
  unfold origOf at h
  cases hd : nodeCodec.decode? x with
  | none => simp [hd] at h
  | some s => rcases s with w | _ <;> simp_all [nodeCodec.decode?_eq_some_iff, origNode]

@[simp] private theorem filterMap_layerNodes (u v j : ℕ) (c : List Bool) :
    (layerNodes u v j c).filterMap origOf = [] := by
  induction c generalizing j <;> simp [layerNodes, *]

private theorem filterMap_walk (u : ℕ) (s : List (ℕ × List Bool)) :
    (walk u s ++ [origNode (endpoint u s)]).filterMap origOf = u :: s.map Prod.fst := by
  induction s generalizing u with
  | nil => simp [walk, endpoint]
  | cons p s ih =>
    rw [walk_append_endpoint]
    simp [ih]

/-- The nodes of the walk from `u` through `s`: original vertices left by the walk, and gadget
nodes of the arcs it follows. -/
private theorem mem_walk {x : ℕ} :
    ∀ {u : ℕ} {s : List (ℕ × List Bool)}, x ∈ walk u s →
      ∃ a ∈ (u :: s.map Prod.fst).dropLast, x = origNode a ∨ ∃ v j b, x = gadgetNode a v j b
  | _, [], h => by simp [walk] at h
  | u, (v, c) :: s, h => by
    simp only [walk, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · exact ⟨u, by simp, .inl rfl⟩
    · obtain ⟨_, -, b, rfl⟩ := mem_layerNodes h
      exact ⟨u, by simp, .inr ⟨v, _, b, rfl⟩⟩
    · obtain ⟨a, ha, hx⟩ := mem_walk h
      exact ⟨a, by simp [ha], hx⟩

/-- A walk whose original vertices are distinct has no repeated nodes. -/
private theorem nodup_walk :
    ∀ {u : ℕ} {s : List (ℕ × List Bool)}, (u :: s.map Prod.fst).dropLast.Nodup →
      (walk u s).Nodup
  | _, [], _ => by simp [walk]
  | u, (v, c) :: s, h => by
    simp only [List.map_cons, List.dropLast_cons_cons, List.nodup_cons] at h
    simp only [walk, List.nodup_cons, List.mem_append, not_or, List.nodup_append]
    refine ⟨⟨fun h' => ?_, fun h' => ?_⟩, nodup_layerNodes .., nodup_walk h.2,
      fun _ hx _ hy hxy => ?_⟩
    · obtain ⟨_, _, _, e⟩ := mem_layerNodes h'
      exact origNode_ne_gadgetNode _ _ _ _ _ e
    · obtain ⟨_, ha, e | ⟨_, _, _, e⟩⟩ := mem_walk h'
      · exact h.1 (origNode_injective e ▸ ha)
      · exact origNode_ne_gadgetNode _ _ _ _ _ e
    · obtain ⟨_, _, _, rfl⟩ := mem_layerNodes hx
      obtain ⟨_, ha, e | ⟨_, _, _, e⟩⟩ := mem_walk (hxy ▸ hy)
      · exact origNode_ne_gadgetNode _ _ _ _ _ e.symm
      · exact h.1 ((gadgetNode_inj.1 e).1 ▸ ha)

/-- The nodes of a walk along arcs of `G` through gadgets of `m` layers are declared. -/
private theorem mem_vertices_of_mem_walk :
    ∀ {u : ℕ} {s : List (ℕ × List Bool)}, (∀ p ∈ s, p.2.length = m) →
      (u :: s.map Prod.fst).IsChain (fun x y => (x, y) ∈ G.edges) →
      (∀ a ∈ u :: s.map Prod.fst, a ∈ G.vertices) →
      ∀ x ∈ walk u s, x ∈ (gadgetGraph m G).vertices
  | _, [], _, _, _, _, hx => by simp [walk] at hx
  | u, (v, c) :: s, hs, hc, hv, x, hx => by
    obtain ⟨huv, hc⟩ := List.isChain_cons_cons.1 hc
    simp only [walk, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | hx
    · exact origNode_mem_vertices_gadgetGraph.2 (hv u List.mem_cons_self)
    · obtain ⟨i, hi, _, rfl⟩ := mem_layerNodes hx
      exact gadgetNode_mem_vertices_gadgetGraph huv (by simpa [hs _ List.mem_cons_self] using hi)
    · exact mem_vertices_of_mem_walk (fun p hp => hs p (List.mem_cons_of_mem _ hp)) hc
        (fun a ha => hv a (List.mem_cons_of_mem _ ha)) x hx

/-- Walks along the same vertices with `m` bits in each step are equal only if their bits are. -/
private theorem walk_injective :
    ∀ {u : ℕ} {s s' : List (ℕ × List Bool)}, s.map Prod.fst = s'.map Prod.fst →
      (∀ p ∈ s, p.2.length = m) → (∀ p ∈ s', p.2.length = m) → walk u s = walk u s' → s = s'
  | _, [], [], _, _, _, _ => rfl
  | _, [], _ :: _, h, _, _, _ | _, _ :: _, [], h, _, _, _ => by simp at h
  | u, (v, c) :: s, (v', c') :: s', h, hs, hs', hw => by
    obtain ⟨rfl, h'⟩ := List.cons.inj (by simpa using h)
    obtain ⟨h1, h2⟩ := List.append_inj (List.cons.inj hw).2
      (by simp [hs _ List.mem_cons_self, hs' _ List.mem_cons_self])
    rw [layerNodes_injective h1, walk_injective h' (fun p hp => hs p (List.mem_cons_of_mem _ hp))
      (fun p hp => hs' p (List.mem_cons_of_mem _ hp)) h2]

/-! ### Cycles of the gadget graph -/

/-- The steps along the vertices `q` with bits `γ i j` for layer `j` of step `i`. -/
private def steps (m : ℕ) (q : List ℕ) (γ : ℕ → ℕ → Bool) : List (ℕ × List Bool) :=
  q.zipIdx.map fun p => (p.1, (List.range m).map (γ p.2))

@[simp] private theorem map_fst_steps (q : List ℕ) (γ : ℕ → ℕ → Bool) :
    (steps m q γ).map Prod.fst = q := by
  simp [steps, Function.comp_def]

private theorem length_snd_of_mem_steps {q : List ℕ} {γ : ℕ → ℕ → Bool} {p : ℕ × List Bool}
    (hp : p ∈ steps m q γ) : p.2.length = m := by
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 hp
  simp

private theorem steps_congr {q : List ℕ} {γ γ' : ℕ → ℕ → Bool}
    (h : ∀ i < q.length, ∀ j < m, γ i j = γ' i j) : steps m q γ = steps m q γ' :=
  List.map_congr_left fun _ hp => Prod.ext rfl <|
    List.map_congr_left fun j hj =>
      h _ (by simpa using (List.mem_zipIdx hp).2.1) j (List.mem_range.1 hj)

/-- Steps with `m` bits each are the steps along their vertices with their bits. -/
private theorem steps_eq {s : List (ℕ × List Bool)} (hs : ∀ p ∈ s, p.2.length = m) :
    steps m (s.map Prod.fst) (fun i j => ((s.getD i (0, [])).2).getD j false) = s := by
  refine List.ext_getElem (by simp [steps]) fun i _ h₂ => Prod.ext (by simp [steps]) ?_
  exact List.ext_getElem (by simp [steps, hs _ (List.getElem_mem h₂)]) fun j _ hj₂ => by
    simp [steps, List.getD_eq_getElem?_getD, h₂, hj₂]

/-- The walk around the gadget graph along the cycle `r` of `G`, starting at the head of `r`,
choosing bit `γ i j` in layer `j` of the gadget of the `i`-th arc. -/
private def cycleWalk (m : ℕ) (r : List ℕ) (γ : ℕ → ℕ → Bool) : List ℕ :=
  walk (r.headD 0) (steps m (r.rotate 1) γ)

private theorem cycleWalk_congr {r : List ℕ} {γ γ' : ℕ → ℕ → Bool}
    (h : ∀ i < r.length, ∀ j < m, γ i j = γ' i j) : cycleWalk m r γ = cycleWalk m r γ' := by
  rw [cycleWalk, cycleWalk, steps_congr (by simpa using h)]

private theorem endpoint_steps_rotate {r : List ℕ} (hr : r ≠ []) (γ : ℕ → ℕ → Bool) :
    endpoint (r.headD 0) (steps m (r.rotate 1) γ) = r.headD 0 := by
  have key : ∀ (u : ℕ) (s : List (ℕ × List Bool)), endpoint u s = (u :: s.map Prod.fst).getLast
      (by simp) := fun u s => by induction s generalizing u <;> simp [endpoint, *]
  obtain ⟨a, r, rfl⟩ := List.exists_cons_of_ne_nil hr
  simp [key]

/-- A cycle of `G` gives a cycle of the gadget graph for every choice of bits. -/
private theorem isSimpleCycle_cycleWalk (hm : 0 < m) {r : List ℕ}
    (hr : G.IsSimpleCycle (r : Cycle ℕ)) (γ : ℕ → ℕ → Bool) :
    (gadgetGraph m G).IsSimpleCycle (cycleWalk m r γ : Cycle ℕ) := by
  obtain ⟨hne, hnd, hv, hc⟩ := Graph.isSimpleCycle_coe.1 hr
  obtain ⟨a, r', rfl⟩ := List.exists_cons_of_ne_nil hne
  have hchain : (a :: (steps m ((a :: r').rotate 1) γ).map Prod.fst).IsChain
      fun x y => (x, y) ∈ G.edges := by
    simpa using Cycle.chain_coe_iff_isChain_append_take_one.1 hc
  have hpath := isChain_walk hm _ _ (fun _ => length_snd_of_mem_steps) hchain
  rw [show endpoint a (steps m ((a :: r').rotate 1) γ) = a from
    endpoint_steps_rotate hne γ] at hpath
  obtain ⟨⟨v, c⟩, s, hs⟩ := List.exists_cons_of_ne_nil
    (show steps m ((a :: r').rotate 1) γ ≠ [] by simp [steps])
  have hcw : cycleWalk m (a :: r') γ = origNode a :: (layerNodes a v 0 c ++ walk v s) := by
    simp only [cycleWalk, List.headD_cons, hs, walk]
  have htake : (cycleWalk m (a :: r') γ).take 1 = [origNode a] := by simp [hcw]
  exact Graph.isSimpleCycle_coe.2 ⟨by simp [hcw],
    nodup_walk (by
      simpa only [map_fst_steps, List.headD_cons, List.rotate_cons_succ, List.rotate_zero,
        ← List.cons_append, List.dropLast_concat] using hnd),
    mem_vertices_of_mem_walk (fun _ => length_snd_of_mem_steps) hchain fun x hx =>
      hv x (by simp only [map_fst_steps, List.mem_cons, List.mem_rotate] at hx ⊢; tauto),
    Cycle.chain_coe_iff_isChain_append_take_one.2 (by rwa [htake])⟩

/-- A cycle of the gadget graph contains an original vertex: the layer index grows along arcs
between gadget nodes. -/
private theorem exists_origNode_mem {p : List ℕ} (hp : p ≠ [])
    (hc : (p : Cycle ℕ).Chain fun x y => (x, y) ∈ (gadgetGraph m G).edges) :
    ∃ v, origNode v ∈ p := by
  by_contra hno
  push Not at hno
  let f : ℕ → ℕ := fun x => match nodeCodec.decode? x with
    | some (.inr (_, .inl j)) | some (.inr (_, .inr j)) => j | _ => 0
  have hgad : ∀ x ∈ p, ∀ y ∈ p, (x, y) ∈ (gadgetGraph m G).edges → f y = f x + 1 := by
    intro x hx y hy hxy
    obtain ⟨⟨_, _⟩, -, h⟩ := mem_edges_gadgetGraph.1 hxy
    rcases mem_gadgetArcs.1 h with ⟨_, rfl, -⟩ | ⟨_, b, b', -, rfl, rfl⟩ | ⟨_, -, rfl⟩
    · exact absurd hx (hno _)
    · cases b <;> cases b' <;> simp [f, gadgetNode]
    · exact absurd hy (hno _)
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hp
  have key : ∀ (l' : List ℕ) (x : ℕ), (∀ z ∈ x :: l', z ∈ a :: l) →
      (x :: l').IsChain (fun x y => (x, y) ∈ (gadgetGraph m G).edges) →
      f ((x :: l').getLast (List.cons_ne_nil _ _)) = f x + l'.length := fun l' => by
    induction l' with
    | nil => simp
    | cons y l' ih =>
      intro x hsub hch
      obtain ⟨hxy, hch⟩ := List.isChain_cons_cons.1 hch
      have h1 := ih y (fun z hz => hsub z (List.mem_cons_of_mem _ hz)) hch
      have h2 := hgad x (hsub x List.mem_cons_self) y (hsub y (by simp)) hxy
      rw [List.getLast_cons (List.cons_ne_nil y l'), h1, h2, List.length_cons]
      omega
  have := key (l ++ [a]) a (fun z hz => by simp at hz ⊢; tauto)
    (by simpa using Cycle.chain_coe_iff_isChain_append_take_one.1 hc)
  simp at this

/-- Every cycle of the gadget graph is the walk around a cycle of `G` for some choice of bits. -/
private theorem exists_eq_cycleWalk (hm : 0 < m) {c : Cycle ℕ}
    (hc : (gadgetGraph m G).IsSimpleCycle c) :
    ∃ (r : List ℕ) (γ : ℕ → ℕ → Bool), G.IsSimpleCycle (r : Cycle ℕ) ∧
      c = (cycleWalk m r γ : Cycle ℕ) :=
  Quotient.inductionOn c (fun p hc => by
    obtain ⟨hne, -, -, hch⟩ := Graph.isSimpleCycle_coe.1 hc
    obtain ⟨u, hu⟩ := exists_origNode_mem hne hch
    obtain ⟨k, hk, hku⟩ := List.getElem_of_mem hu
    set p' := p.rotate k
    rw [show (⟦p⟧ : Cycle ℕ) = (p' : Cycle ℕ) from Cycle.coe_eq_coe.2 ⟨k, rfl⟩] at hc ⊢
    obtain ⟨hne', hnd', hv', hch'⟩ := Graph.isSimpleCycle_coe.1 hc
    obtain ⟨a, L, hL⟩ := List.exists_cons_of_ne_nil hne'
    obtain rfl : a = origNode u := Option.some.inj <| by
      rw [← List.head?_cons (a := a) (l := L), ← hL, List.head?_rotate hk,
        List.getElem?_eq_getElem hk, hku]
    obtain ⟨s, hs, hst, hsm, hsc⟩ := decompose hm (L ++ [origNode u]) u u
      (by simpa [hL] using Cycle.chain_coe_iff_isChain_append_take_one.1 hch')
      (by rw [← List.cons_append, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_singleton])
    have hws : walk u s = p' := hL.symm ▸
      List.append_cancel_right (by rwa [hst, ← List.cons_append] at hs)
    have hru : p'.filterMap origOf ++ [u] = u :: s.map Prod.fst := by
      simpa [hst, hws] using filterMap_walk u s
    rcases hr : p'.filterMap origOf with _ | ⟨b, r'⟩
    · simp only [hr, List.nil_append, List.cons.injEq] at hru
      exact absurd (by simpa [List.map_eq_nil_iff.1 hru.2.symm, walk] using hws.symm) hne'
    · simp only [hr, List.cons_append, List.cons.injEq] at hru
      obtain ⟨rfl, hrot⟩ := hru
      refine ⟨b :: r', fun i j => ((s.getD i (0, [])).2).getD j false,
        Graph.isSimpleCycle_coe.2 ⟨List.cons_ne_nil _ _,
          hr ▸ hnd'.filterMap fun _ _ _ hb hb' => by
            rw [eq_origNode_of_origOf hb, eq_origNode_of_origOf hb'],
          fun v hv'' => by
            obtain ⟨x, hx, hxv⟩ := List.mem_filterMap.1 (hr ▸ hv'')
            exact origNode_mem_vertices_gadgetGraph.1 (eq_origNode_of_origOf hxv ▸ hv' x hx),
          Cycle.chain_coe_iff_isChain_append_take_one.2 (by simpa [hrot] using hsc)⟩, ?_⟩
      rw [cycleWalk, List.headD_cons, List.rotate_cons_succ, List.rotate_zero, hrot,
        steps_eq hsm, hws]) hc

/-! ### Counting -/

/-- `γ` extended by `false` outside `Fin k × Fin m`. -/
private def extend (k m : ℕ) (β : Fin k → Fin m → Bool) (i j : ℕ) : Bool :=
  if h : i < k ∧ j < m then β ⟨i, h.1⟩ ⟨j, h.2⟩ else false

/-- A Hamiltonian cycle of `G` gives `2 ^ (m * n)` cycles of the gadget graph. -/
theorem two_pow_le_of_mem_DirHamCycle (hm : 0 < m) (h : G ∈ DirHamCycle) :
    2 ^ (m * G.distinctVertices.length) ≤ SharpCycle (gadgetGraph m G) := by
  obtain ⟨r, hnd, hall, hne, hc⟩ := h
  have hlen : r.length = G.distinctVertices.length := by
    rw [Graph.length_distinctVertices, ← List.toFinset_card_of_nodup hnd]
    exact congrArg Finset.card (Finset.ext fun v => by simp [hall])
  have hr : G.IsSimpleCycle (r : Cycle ℕ) :=
    Graph.isSimpleCycle_coe.2 ⟨hne, hnd, fun v hv => (hall v).1 hv, hc⟩
  set n := G.distinctVertices.length
  let F : (Fin n → Fin m → Bool) → Cycle ℕ := fun β => (cycleWalk m r (extend n m β) : Cycle ℕ)
  have hhead :
      ∀ β, (cycleWalk m r (extend n m β)).head? = some (origNode (r.headD 0)) := fun β => by
    obtain ⟨⟨_, _⟩, _, hs⟩ := List.exists_cons_of_ne_nil
      (show steps m (r.rotate 1) (extend n m β) ≠ [] by simpa [steps] using hne)
    simp [cycleWalk, hs, walk]
  have hF : Function.Injective F := fun β β' hββ' => by
    obtain ⟨k, hk⟩ := Cycle.coe_eq_coe.1 hββ'
    have hnd₁ := Graph.isSimpleCycle_coe.1 (isSimpleCycle_cycleWalk hm hr (extend n m β))
    set l := cycleWalk m r (extend n m β)
    have hlpos : 0 < l.length := List.length_pos_of_ne_nil hnd₁.1
    have hkm : k % l.length < l.length := Nat.mod_lt _ hlpos
    have h0 : k % l.length = 0 := (hnd₁.2.1.getElem_inj_iff (i := k % l.length) (j := 0)).1 <|
      Option.some.inj <| by
        rw [← List.getElem?_eq_getElem hkm, ← List.head?_rotate hkm, List.rotate_mod, hk,
          hhead, ← hhead β, List.head?_eq_getElem?, List.getElem?_eq_getElem hlpos]
    have heq : l = cycleWalk m r (extend n m β') := by
      rwa [← List.rotate_mod, h0, List.rotate_zero] at hk
    have hs := walk_injective (m := m) (u := r.headD 0) (by simp)
      (fun _ => length_snd_of_mem_steps) (fun _ => length_snd_of_mem_steps) heq
    funext i j
    have hi : i.val < (r.rotate 1).length := by simp [hlen]
    have := congrArg (fun s => (s[i.val]?).bind fun p => p.2[j.val]?) hs
    simp only [steps, List.getElem?_map, List.getElem?_zipIdx, List.getElem?_eq_getElem hi,
      Option.map_some, Option.bind_some, List.getElem?_range j.isLt, Nat.zero_add,
      Option.some.injEq, extend, i.isLt, j.isLt, and_self, ↓reduceDIte] at this
    exact this
  calc 2 ^ (m * n) = Nat.card (Fin n → Fin m → Bool) := by simp [pow_mul]
    _ = (Set.range F).ncard := by
        rw [← Set.image_univ, Set.ncard_image_of_injective _ hF, Set.ncard_univ]
    _ ≤ SharpCycle (gadgetGraph m G) := Set.ncard_le_ncard
        (by rintro _ ⟨_, rfl⟩; exact isSimpleCycle_cycleWalk hm hr _) (finite_setOf_isSimpleCycle _)

/-- A graph with `n` distinct vertices has at most `2 ^ n * n !` lists of distinct vertices. -/
private theorem length_nodupLists_lt (G : Graph) :
    4 * (nodupLists G.distinctVertices).length < 2 ^ layers G := by
  set n := G.distinctVertices.length
  have h : (nodupLists G.distinctVertices).length < 2 ^ (n * n + n + 1) :=
    calc (nodupLists G.distinctVertices).length ≤ 2 ^ n * n.factorial := length_nodupLists_le _
      _ ≤ 2 ^ n * (2 ^ n) ^ n := Nat.mul_le_mul_left _ <|
          (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le n)
      _ = 2 ^ (n + n * n) := by rw [← pow_mul, ← pow_add]
      _ < 2 ^ (n * n + n + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
  have hpow : 2 ^ layers G = 4 * 2 ^ (n * n + n + 1) := by
    rw [layers]
    ring
  omega

/-- Without a Hamiltonian cycle, four times the gadget cycle count is below `2 ^ (m * n)`. -/
theorem four_mul_lt_two_pow_of_notMem_DirHamCycle (h : G ∉ DirHamCycle) :
    4 * SharpCycle (reduce G) < 2 ^ (layers G * G.distinctVertices.length) := by
  set n := G.distinctVertices.length
  set m := layers G
  have hshort : ∀ r : List ℕ, G.IsSimpleCycle (r : Cycle ℕ) → r.length < n := fun r hr => by
    obtain ⟨hne, hnd, hv, hc⟩ := Graph.isSimpleCycle_coe.1 hr
    have hsub : ∀ v ∈ r, v ∈ G.vertices.toFinset := fun v hv' => List.mem_toFinset.2 (hv v hv')
    refine lt_of_le_of_ne ((hnd.length_le_card_of_subset hsub).trans_eq
        (Graph.length_distinctVertices G).symm)
      fun heq => h ⟨r, hnd, fun v => ⟨hv v, fun hv' => hnd.mem_of_subset_of_card_le_length hsub
        (heq.trans (Graph.length_distinctVertices G)).ge (List.mem_toFinset.2 hv')⟩, hne, hc⟩
  let T : Finset (List ℕ × (Fin (n - 1) → Fin m → Bool)) :=
    ((nodupLists G.distinctVertices).toFinset.filter fun r => r.length < n) ×ˢ Finset.univ
  have hcount : SharpCycle (reduce G) ≤ T.card := by
    refine ((Set.ncard_le_ncard (s := {c : Cycle ℕ | (reduce G).IsSimpleCycle c})
      (t := ↑(T.image fun x => (cycleWalk m x.1 (extend (n - 1) m x.2) : Cycle ℕ)))
      (fun c hc => ?_) (Finset.finite_toSet _)).trans_eq (Set.ncard_coe_finset _)).trans
      Finset.card_image_le
    obtain ⟨r, γ, hr, rfl⟩ := exists_eq_cycleWalk (by simp [layers]) hc
    obtain ⟨-, hnd, hv, -⟩ := Graph.isSimpleCycle_coe.1 hr
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨(r, fun i j => γ i j),
      Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨List.mem_toFinset.2 (mem_nodupLists hnd fun v h =>
        Graph.mem_distinctVertices.2 (hv v h)), hshort r hr⟩, Finset.mem_univ _⟩,
      congrArg (fun l : List ℕ => (l : Cycle ℕ)) <| cycleWalk_congr fun i hi j hj => by
        have := hshort r hr
        simp [extend, show i < n - 1 by simp at hi; omega, hj]⟩)
  rcases Nat.eq_zero_or_pos n with hn | hn
  · have h0 : SharpCycle (reduce G) = 0 := by simpa [T, hn] using hcount
    simp [h0]
  · calc 4 * SharpCycle (reduce G) ≤ 4 * T.card := by omega
      _ ≤ (4 * (nodupLists G.distinctVertices).length) * (2 ^ m) ^ (n - 1) := by
          simp only [T, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_bool, ← mul_assoc]
          gcongr
          exact (Finset.card_filter_le _ _).trans (List.toFinset_card_le _)
      _ < 2 ^ m * (2 ^ m) ^ (n - 1) :=
          Nat.mul_lt_mul_of_pos_right (length_nodupLists_lt G) (by positivity)
      _ = 2 ^ (m * n) := by rw [← pow_succ', ← pow_mul, Nat.sub_add_cancel hn]

/-- **Theorem 9.4, the reduction** [Arora and Barak, Theorem 9.4][AroraBarak07]: with `n`
distinct vertices and `m = n * n + n + 3` layers, `G` has a Hamiltonian cycle exactly when the
gadget graph has at least `2 ^ (m * n)` simple cycles. -/
theorem mem_DirHamCycle_iff (G : Graph) :
    G ∈ DirHamCycle ↔ 2 ^ (layers G * G.distinctVertices.length) ≤ SharpCycle (reduce G) :=
  ⟨two_pow_le_of_mem_DirHamCycle (by simp [layers]),
    fun h => by_contra fun hG => by have := four_mul_lt_two_pow_of_notMem_DirHamCycle hG; omega⟩

/-! ### Polynomial time -/

section PolyTime

open Turing.MultiTapeTM ComputableInPolyTime

/-- The node of an original vertex is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_origNode {α : Type} {enc : α ↪ List Bool} {v : α → ℕ}
    (hv : ComputableInPolyTime v enc encNat) :
    ComputableInPolyTime (fun a => origNode (v a)) enc encNat := by
  simp only [origNode, nodeCodec, NatCodec.sum_inl, NatCodec.nat_apply]
  fun_prop

/-- The gadget nodes are computable in polynomial time, from binary arc ends and a unary layer. -/
@[fun_prop]
theorem computableInPolyTime_gadgetNode {α : Type} {enc : α ↪ List Bool} {u v j : α → ℕ}
    {b : α → Bool} (hu : ComputableInPolyTime u enc encNat)
    (hv : ComputableInPolyTime v enc encNat) (hj : ComputableInPolyTime j enc encUnary)
    (hb : ComputableInPolyTime b enc encBool) :
    ComputableInPolyTime (fun a => gadgetNode (u a) (v a) (j a) (b a)) enc encNat := by
  have hinner : ComputableInPolyTime
      (fun a => (NatCodec.nat.sum .nat) (if b a then Sum.inr (j a) else Sum.inl (j a)))
      enc encNat :=
    (NatCodec.computableInPolyTime_sum NatCodec.computableInPolyTime_nat_unary
      NatCodec.computableInPolyTime_nat_unary).comp (by polytime)
  simp only [gadgetNode, nodeCodec, NatCodec.sum_inr, NatCodec.pair_apply, NatCodec.nat_apply]
  fun_prop

/-- The number of layers is computable in polynomial time in unary. -/
@[fun_prop]
theorem computableInPolyTime_layers : ComputableInPolyTime layers encGraph encUnary := by
  fun_prop [layers]

/-- **The reduction is polynomial-time.** -/
@[fun_prop]
theorem computableInPolyTime_reduce : ComputableInPolyTime reduce encGraph encGraph := by
  polytime [reduce, gadgetGraph, gadgetVertices, gadgetArcs]

/-- A factor-two estimate of the cycle count decides Hamiltonicity using the factor-four gap.
The inequalities avoid division: `#CYCLE ≤ 2A` and `A ≤ 2#CYCLE`. -/
theorem DirHamCycle_mem_P_of_approx {A : Graph → ℕ}
    (hA : ComputableInPolyTime A encGraph encNat)
    (hlo : ∀ G, SharpCycle G ≤ 2 * A G) (hhi : ∀ G, A G ≤ 2 * SharpCycle G) :
    DirHamCycle ∈ P encGraph :=
  ⟨fun G => !decide (2 * A (reduce G) < 2 ^ (layers G * G.distinctVertices.length)),
    by have := hA.comp computableInPolyTime_reduce
       have := (length_list encNat).comp Graph.computableInPolyTime_distinctVertices
       have := computableInPolyTime_layers
       fun_prop,
    fun G => by
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
      exact ⟨fun hG => (two_pow_le_of_mem_DirHamCycle (by simp [layers]) hG).trans (hlo _),
        fun hG => of_not_not fun hn => by
          have := four_mul_lt_two_pow_of_notMem_DirHamCycle hn
          have := hhi (reduce G)
          omega⟩⟩

/-- **Theorem 9.4, decision** [Arora and Barak, Theorem 9.4][AroraBarak07]: if the number of
simple cycles is computable in polynomial time with binary output, then `DirHamCycle ∈ P`. -/
theorem DirHamCycle_mem_P (h : ComputableInPolyTime SharpCycle encGraph encNat) :
    DirHamCycle ∈ P encGraph :=
  DirHamCycle_mem_P_of_approx h (fun _ => by omega) (fun _ => by omega)

end PolyTime

end SharpCycle

/-- **Arora–Barak, Theorem 9.4** [Arora and Barak, Theorem 9.4][AroraBarak07]: if `#CYCLE`, the
number of simple directed cycles, is computable in polynomial time with binary output, then
`P = NP`, for every encoding. -/
theorem P_eq_NP_of_computableInPolyTime_SharpCycle
    (h : Turing.MultiTapeTM.ComputableInPolyTime SharpCycle encGraph Turing.MultiTapeTM.encNat)
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc :=
  DirHamCycle_npComplete.P_eq_NP_of_mem_P (SharpCycle.DirHamCycle_mem_P h) enc

/-- **Arora–Barak, Chapter 9, Exercise 5** (2007-01-08 draft, printed p. 185 / PDF p. 201):
a deterministic polynomial-time factor-`1/2` approximation to `#CYCLE` implies `P = NP`.
For binary natural output the guarantee `#CYCLE/2 ≤ A ≤ 2#CYCLE` is written without division. -/
theorem P_eq_NP_of_polyTime_approx_SharpCycle {A : Graph → ℕ}
    (hA : Turing.MultiTapeTM.ComputableInPolyTime A encGraph Turing.MultiTapeTM.encNat)
    (hlo : ∀ G, SharpCycle G ≤ 2 * A G) (hhi : ∀ G, A G ≤ 2 * SharpCycle G)
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc :=
  DirHamCycle_npComplete.P_eq_NP_of_mem_P (SharpCycle.DirHamCycle_mem_P_of_approx hA hlo hhi) enc

end Cslib.Complexity
