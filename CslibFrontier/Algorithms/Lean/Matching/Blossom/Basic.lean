/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Matching.WeightedDuality
import CslibFrontier.Foundations.Data.List.Finset

/-!
# Inductive Laminar Blossom Trees and Base Rerooting

This module defines an inductive representation of nested (laminar) blossoms for Edmonds'
weighted blossom algorithm ([Edmonds1965]; [KorteVygen2018], Chapter 11) and proves the
core structural invariants and base-rerooting (alternating-path lifting) theorems.

This is an intermediate milestone (M2 of `#20970`): it provides the blossom data structure,
internal matching extraction, cut-fullness certificates, and base rerooting, not the full
polynomial-time matching algorithm or Christofides `3/2`-approximation.

## Model

A `Blossom n` on `Fin n` is either a singleton vertex `leaf v` or a contracted odd cycle
`node weight head tail` of sub-blossoms (`head :: tail` has odd length at least `3`), where each
`BlossomSlot (Blossom n) n` pairs a sub-blossom `sub` with an oriented `CycleEdge n` connecting
`exitVert ∈ sub.verts` to `nextEntry` in the next slot around the cycle.

The first entry `head` holds the blossom's base (`base b = head.sub.base`). The odd-indexed slots
of `head :: tail` (pairs `(e₁, e₂), (e₃, e₄), …` in `tail`) supply the matched cycle edges joining
the bases of consecutive sub-blossoms. Consequently:

1. `b.internalMatching` covers every vertex of `b.verts` except `b.base`, each exactly once
   (`endpoints_internalMatching_perm`);
2. every structurally valid blossom has odd cardinality (`odd_card_verts`), and every non-trivial
   blossom has cardinality at least `3` (`three_le_card_verts`);
3. any perfect matching extending `b.internalMatching` crosses every nested odd cut of `b` exactly
   once (`countP_crossesCut_eq_one_of_extends`);
4. `b.reroot w` shifts the base of `b` to any `w ∈ b.verts` while preserving `verts`,
   `StructValid`, all odd-cut duals up to permutation, and tightness under any symmetric edge
   predicate.

## Main definitions

* `Cslib.Algorithms.Lean.Matching.CycleEdge`, `Cslib.Algorithms.Lean.Matching.BlossomSlot`,
  `Cslib.Algorithms.Lean.Matching.Blossom`: oriented cycle edges, cycle slots, and laminar blossom
  trees.
* `Cslib.Algorithms.Lean.Matching.Blossom.verts`, `Cslib.Algorithms.Lean.Matching.Blossom.base`:
  vertex set and base vertex of a blossom.
* `Cslib.Algorithms.Lean.Matching.Blossom.internalMatching`,
  `Cslib.Algorithms.Lean.Matching.Blossom.allEdges`: internal matching edges and all cycle edges.
* `Cslib.Algorithms.Lean.Matching.Blossom.oddSetEntries`,
  `Cslib.Algorithms.Lean.Matching.Blossom.toOddSets`: nested odd-cut duals carried by a blossom.
* `Cslib.Algorithms.Lean.Matching.Blossom.nonTrivialCount`: count of non-trivial (`node`) blossoms.
* `Cslib.Algorithms.Lean.Matching.Blossom.StructValid`: structural well-formedness of a blossom.
* `Cslib.Algorithms.Lean.Matching.Blossom.reroot`: base-shifting (path lifting) through nested
  blossoms.

## Main results

* `Blossom.base_mem_verts`: `b.base ∈ b.verts`.
* `Blossom.endpoints_internalMatching_perm`, `Blossom.perm_bases_append_internalMatching`:
  `(b.base :: endpoints b.internalMatching).Perm b.verts.toList` and its extension across lists of
  blossoms.
* `Blossom.odd_card_verts`, `Blossom.three_le_card_verts`, `Blossom.mem_verts_of_mem_allEdges`,
  `Blossom.two_mul_nonTrivialCount_le_card`, `Blossom.treeSize_le_two_mul_card`: odd cardinality,
  size `≥ 3`, cycle-edge endpoint containment, and blossom node-count bounds.
* `Blossom.countP_crossesCut_eq_one_of_extends`: every nested odd cut in `b` is crossed once by
  any perfect matching extending `b.internalMatching`.
* `Blossom.verts_reroot`, `Blossom.oddSetEntries_reroot_perm`, `Blossom.allEdges_reroot_symm`,
  `Blossom.base_reroot`: unconditional invariance and base shifting under `reroot`.
* `Blossom.structValid_reroot`: structural validity preservation under `reroot`.

## References

* [J. Edmonds, *Maximum matching and a polyhedron with 0,1-vertices*][Edmonds1965]
* [B. Korte, J. Vygen, *Combinatorial Optimization: Theory and Algorithms*][KorteVygen2018],
  Chapter 11.
-/

public section

namespace Cslib.Algorithms.Lean.Matching

open Cslib.Algorithms.Lean.VertexCover

/-! ### Cycle edges, slots, and inductive blossom trees -/

/-- An oriented connecting edge `(exitVert, nextEntry)` between consecutive blossom cycle slots. -/
@[ext]
structure CycleEdge (n : ℕ) where
  /-- Vertex inside the current slot's sub-blossom where the cycle edge leaves. -/
  exitVert : Fin n
  /-- Vertex inside the next slot's sub-blossom where the cycle edge enters. -/
  nextEntry : Fin n
  deriving DecidableEq

/-- View a `CycleEdge` as an ordered pair `(exitVert, nextEntry)`. -/
@[expose] def CycleEdge.toPair {n : ℕ} (e : CycleEdge n) : Fin n × Fin n :=
  (e.exitVert, e.nextEntry)

/-- One slot in a blossom's odd cycle: a sub-blossom `sub` and its outgoing `CycleEdge`. -/
@[ext]
structure BlossomSlot (α : Type*) (n : ℕ) where
  /-- Sub-blossom at this slot. -/
  sub : α
  /-- Connecting edge to the next slot around the cycle. -/
  edge : CycleEdge n
  deriving DecidableEq

/-- A laminar blossom tree on `Fin n`: either a singleton vertex `leaf v` or a contracted odd
cycle `node weight head tail` of sub-blossoms with nonnegative dual weight `weight`. -/
inductive Blossom (n : ℕ) where
  | leaf (v : Fin n) : Blossom n
  | node (weight : ℕ) (head : BlossomSlot (Blossom n) n)
      (tail : List (BlossomSlot (Blossom n) n)) : Blossom n

variable {n : ℕ}

namespace Blossom

theorem sizeOf_sub_lt_slot (s : BlossomSlot (Blossom n) n) :
    sizeOf s.sub < sizeOf s := by
  cases s; simp; omega

theorem sizeOf_sub_lt_node_head (w : ℕ) (head : BlossomSlot (Blossom n) n)
    (tail : List (BlossomSlot (Blossom n) n)) :
    sizeOf head.sub < sizeOf (Blossom.node w head tail) := by
  have := sizeOf_sub_lt_slot head
  simp; omega

theorem sizeOf_sub_lt_node_of_mem (w : ℕ) (head : BlossomSlot (Blossom n) n)
    (tail : List (BlossomSlot (Blossom n) n)) {s : BlossomSlot (Blossom n) n}
    (hs : s ∈ head :: tail) :
    sizeOf s.sub < sizeOf (Blossom.node w head tail) := by
  have h1 := sizeOf_sub_lt_slot s
  rcases List.mem_cons.mp hs with rfl | hs
  · simp; omega
  · have h2 := List.sizeOf_lt_of_mem hs
    simp; omega

/-! ### Structural accessors -/

/-- Tree node count (computable termination measure for recursive blossom operations). -/
@[expose] def treeSize : Blossom n → ℕ
  | .leaf _ => 1
  | .node _w head tail =>
      1 + ((head :: tail).attach.map fun ⟨s, _hs⟩ => s.sub.treeSize).sum
termination_by b => sizeOf b
decreasing_by simpa only [Blossom.node.sizeOf_spec] using sizeOf_sub_lt_node_of_mem _w head tail _hs

theorem treeSize_leaf (v : Fin n) : (Blossom.leaf v).treeSize = 1 := by
  rw [treeSize]

theorem treeSize_node (w : ℕ) (head : BlossomSlot (Blossom n) n)
    (tail : List (BlossomSlot (Blossom n) n)) :
    (Blossom.node w head tail).treeSize =
      1 + ((head :: tail).map fun s => s.sub.treeSize).sum := by
  rw [treeSize]
  congr 2
  rw [List.map_attach_eq_pmap, List.pmap_eq_map]

theorem treeSize_sub_lt_node_of_mem (w : ℕ) (head : BlossomSlot (Blossom n) n)
    (tail : List (BlossomSlot (Blossom n) n)) {s : BlossomSlot (Blossom n) n}
    (hs : s ∈ head :: tail) :
    s.sub.treeSize < (Blossom.node w head tail).treeSize := by
  rw [treeSize_node]
  have hle : s.sub.treeSize ≤ ((head :: tail).map fun t => t.sub.treeSize).sum :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hs)
  omega

/-- Vertex set covered by a blossom tree. -/
@[expose] def verts : Blossom n → Finset (Fin n)
  | .leaf v => {v}
  | .node _w head tail =>
      ((head :: tail).attach.map fun ⟨s, _hs⟩ => s.sub.verts).foldr (· ∪ ·) ∅
termination_by b => sizeOf b
decreasing_by simpa only [Blossom.node.sizeOf_spec] using sizeOf_sub_lt_node_of_mem _w head tail _hs

theorem verts_leaf (v : Fin n) : (Blossom.leaf v).verts = {v} := by
  rw [verts]

theorem verts_node (w : ℕ) (head : BlossomSlot (Blossom n) n)
    (tail : List (BlossomSlot (Blossom n) n)) :
    (Blossom.node w head tail).verts =
      ((head :: tail).map fun s => s.sub.verts).foldr (· ∪ ·) ∅ := by
  rw [verts]
  congr 1
  rw [List.map_attach_eq_pmap, List.pmap_eq_map]

/-- The base vertex of a blossom (the base of its first cycle slot). -/
@[expose] def base : Blossom n → Fin n
  | .leaf v => v
  | .node _w head _tail => head.sub.base
termination_by b => sizeOf b
decreasing_by simpa only [Blossom.node.sizeOf_spec] using sizeOf_sub_lt_node_head _w head _tail

theorem base_leaf (v : Fin n) : (Blossom.leaf v).base = v := by
  rw [base]

theorem base_node (w : ℕ) (head : BlossomSlot (Blossom n) n)
    (tail : List (BlossomSlot (Blossom n) n)) :
    (Blossom.node w head tail).base = head.sub.base := by
  rw [base]

/-- Matched cycle edges of `tail` (slots `(0, 1), (2, 3), …` in `tail`, corresponding to odd
indices of `head :: tail`). -/
@[expose] def oddSlotEdges : List (BlossomSlot (Blossom n) n) → List (Fin n × Fin n)
  | e₁ :: _ :: rest => e₁.edge.toPair :: oddSlotEdges rest
  | _ => []

/-- All matched edges strictly inside a blossom tree. -/
@[expose] def internalMatching : Blossom n → List (Fin n × Fin n)
  | .leaf _ => []
  | .node _w head tail =>
      ((head :: tail).attach.flatMap fun ⟨s, _hs⟩ => s.sub.internalMatching) ++ oddSlotEdges tail
termination_by b => sizeOf b
decreasing_by simpa only [Blossom.node.sizeOf_spec] using sizeOf_sub_lt_node_of_mem _w head tail _hs

theorem internalMatching_leaf (v : Fin n) : (Blossom.leaf v).internalMatching = [] := by
  rw [internalMatching]

theorem internalMatching_node (w : ℕ) (head : BlossomSlot (Blossom n) n)
    (tail : List (BlossomSlot (Blossom n) n)) :
    (Blossom.node w head tail).internalMatching =
      ((head :: tail).flatMap fun s => s.sub.internalMatching) ++ oddSlotEdges tail := by
  rw [internalMatching]
  congr 1
  rw [List.flatMap_def, List.map_attach_eq_pmap, List.pmap_eq_map, ← List.flatMap_def]

/-- All cycle edges occurring anywhere inside a blossom tree. -/
@[expose] def allEdges : Blossom n → List (Fin n × Fin n)
  | .leaf _ => []
  | .node _w head tail =>
      ((head :: tail).attach.flatMap fun ⟨s, _hs⟩ => s.sub.allEdges) ++
        (head :: tail).map fun s => s.edge.toPair
termination_by b => sizeOf b
decreasing_by simpa only [Blossom.node.sizeOf_spec] using sizeOf_sub_lt_node_of_mem _w head tail _hs

theorem allEdges_leaf (v : Fin n) : (Blossom.leaf v).allEdges = [] := by
  rw [allEdges]

theorem allEdges_node (w : ℕ) (head : BlossomSlot (Blossom n) n)
    (tail : List (BlossomSlot (Blossom n) n)) :
    (Blossom.node w head tail).allEdges =
      ((head :: tail).flatMap fun s => s.sub.allEdges) ++
        (head :: tail).map fun s => s.edge.toPair := by
  rw [allEdges]
  congr 1
  rw [List.flatMap_def, List.map_attach_eq_pmap, List.pmap_eq_map, ← List.flatMap_def]

/-- Raw `(verts, weight)` pairs for every non-trivial blossom in the tree (pre-order). -/
@[expose] def oddSetEntries : Blossom n → List (Finset (Fin n) × ℕ)
  | .leaf _ => []
  | .node w head tail =>
      ((Blossom.node w head tail).verts, w) ::
        (head :: tail).attach.flatMap fun ⟨s, _hs⟩ => s.sub.oddSetEntries
termination_by b => sizeOf b
decreasing_by simpa only [Blossom.node.sizeOf_spec] using sizeOf_sub_lt_node_of_mem w head tail _hs

theorem oddSetEntries_leaf (v : Fin n) : (Blossom.leaf v).oddSetEntries = [] := by
  rw [oddSetEntries]

theorem oddSetEntries_node (w : ℕ) (head : BlossomSlot (Blossom n) n)
    (tail : List (BlossomSlot (Blossom n) n)) :
    (Blossom.node w head tail).oddSetEntries =
      ((Blossom.node w head tail).verts, w) ::
        (head :: tail).flatMap fun s => s.sub.oddSetEntries := by
  rw [oddSetEntries]
  congr 1
  rw [List.flatMap_def, List.map_attach_eq_pmap, List.pmap_eq_map, ← List.flatMap_def]

/-- Number of non-trivial (`node`) blossoms in the tree. -/
@[expose] def nonTrivialCount : Blossom n → ℕ
  | .leaf _ => 0
  | .node _w head tail =>
      1 + ((head :: tail).attach.map fun ⟨s, _hs⟩ => s.sub.nonTrivialCount).sum
termination_by b => sizeOf b
decreasing_by simpa only [Blossom.node.sizeOf_spec] using sizeOf_sub_lt_node_of_mem _w head tail _hs

theorem nonTrivialCount_leaf (v : Fin n) : (Blossom.leaf v).nonTrivialCount = 0 := by
  rw [nonTrivialCount]

theorem nonTrivialCount_node (w : ℕ) (head : BlossomSlot (Blossom n) n)
    (tail : List (BlossomSlot (Blossom n) n)) :
    (Blossom.node w head tail).nonTrivialCount =
      1 + ((head :: tail).map fun s => s.sub.nonTrivialCount).sum := by
  rw [nonTrivialCount]
  congr 2
  rw [List.map_attach_eq_pmap, List.pmap_eq_map]

/-! ### Basic membership and inclusion lemmas -/

private theorem mem_foldr_union_iff {l : List (Finset (Fin n))} {v : Fin n} :
    v ∈ l.foldr (· ∪ ·) ∅ ↔ ∃ s ∈ l, v ∈ s := by
  induction l with
  | nil => simp
  | cons s l ih => simp [ih]

theorem mem_verts_node_iff {w : ℕ} {head : BlossomSlot (Blossom n) n}
    {tail : List (BlossomSlot (Blossom n) n)} {v : Fin n} :
    v ∈ (Blossom.node w head tail).verts ↔ ∃ s ∈ head :: tail, v ∈ s.sub.verts := by
  rw [verts_node, mem_foldr_union_iff]
  simp

/-- Every blossom's base belongs to its vertex set. -/
theorem base_mem_verts : ∀ b : Blossom n, b.base ∈ b.verts
  | .leaf v => by simp [base_leaf, verts_leaf]
  | .node w head tail => by
    rw [base_node, mem_verts_node_iff]
    have hsz := sizeOf_sub_lt_node_head w head tail
    exact ⟨head, List.mem_cons_self, base_mem_verts head.sub⟩
termination_by b => sizeOf b
decreasing_by simpa only [Blossom.node.sizeOf_spec] using hsz

private theorem mem_oddSlotEdges_imp_mem_map_edge {l : List (BlossomSlot (Blossom n) n)}
    {x : Fin n × Fin n} (hx : x ∈ oddSlotEdges l) :
    x ∈ l.map fun s => s.edge.toPair := by
  fun_induction oddSlotEdges l with
  | case1 e₁ e₂ rest ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih hx))
  | case2 => cases hx

/-- Every internal matching edge of a blossom appears in `b.allEdges`. -/
theorem mem_allEdges_of_mem_internalMatching :
    ∀ {b : Blossom n} {x : Fin n × Fin n}, x ∈ b.internalMatching → x ∈ b.allEdges
  | .leaf v, x, hx => by rw [internalMatching_leaf] at hx; cases hx
  | .node w head tail, x, hx => by
    rw [internalMatching_node, List.mem_append] at hx
    rw [allEdges_node, List.mem_append]
    rcases hx with hx | hx
    · left
      rw [List.mem_flatMap] at hx ⊢
      obtain ⟨s, hs, hxs⟩ := hx
      have hsz := sizeOf_sub_lt_node_of_mem w head tail hs
      exact ⟨s, hs, mem_allEdges_of_mem_internalMatching hxs⟩
    · right
      exact List.mem_cons_of_mem _ (mem_oddSlotEdges_imp_mem_map_edge hx)
termination_by b => sizeOf b
decreasing_by simpa only [Blossom.node.sizeOf_spec] using hsz

/-! ### Structural validity -/

/-- The entries of `tail` pair up as `(e₁, e₂), (e₃, e₄), …` with each odd slot's connecting edge
joining `e₁.sub.base` to `e₂.sub.base`. -/
@[expose] def OddSlotsMatched : List (BlossomSlot (Blossom n) n) → Prop
  | [] => True
  | [_] => False
  | e₁ :: e₂ :: rest =>
      e₁.edge.exitVert = e₁.sub.base ∧ e₁.edge.nextEntry = e₂.sub.base ∧ OddSlotsMatched rest

theorem OddSlotsMatched.even_length {l : List (BlossomSlot (Blossom n) n)}
    (h : OddSlotsMatched l) : Even l.length := by
  fun_induction OddSlotsMatched l with
  | case1 => exact ⟨0, rfl⟩
  | case2 => exact False.elim h
  | case3 e₁ e₂ rest ih =>
    obtain ⟨k, hk⟩ := ih h.2.2
    exact ⟨k + 1, by simp [hk]; omega⟩

theorem OddSlotsMatched.append {l₁ l₂ : List (BlossomSlot (Blossom n) n)}
    (h₁ : OddSlotsMatched l₁) (h₂ : OddSlotsMatched l₂) : OddSlotsMatched (l₁ ++ l₂) := by
  fun_induction OddSlotsMatched l₁ with
  | case1 => exact h₂
  | case2 => exact False.elim h₁
  | case3 e₁ e₂ rest ih => exact ⟨h₁.1, h₁.2.1, ih h₁.2.2⟩

theorem endpoints_oddSlotEdges {l : List (BlossomSlot (Blossom n) n)} (h : OddSlotsMatched l) :
    endpoints (oddSlotEdges l) = l.map fun s => s.sub.base := by
  fun_induction OddSlotsMatched l with
  | case1 => rfl
  | case2 => exact False.elim h
  | case3 e₁ e₂ rest ih =>
    simp only [oddSlotEdges, endpoints, CycleEdge.toPair, List.map_cons, h.1, h.2.1, ih h.2.2]

/-- Cyclic endpoint alignment for a ring of cycle slots: each slot's `exitVert` lies in its own
sub-blossom and its `nextEntry` lies in the next slot's sub-blossom (wrapping modulo length). -/
@[expose] def RingAligned (ring : List (BlossomSlot (Blossom n) n)) : Prop :=
  ∀ (i : ℕ) (hi : i < ring.length),
    ring[i].edge.exitVert ∈ ring[i].sub.verts ∧
      ring[i].edge.nextEntry ∈
        (ring[(i + 1) % ring.length]'(Nat.mod_lt _ (by omega))).sub.verts

/-- Structural well-formedness of a laminar blossom tree: every contracted cycle has odd length
`≥ 3`, pairwise disjoint sub-blossom vertex sets, aligned cyclic edges, base-aligned matched odd
slots, and structurally valid sub-blossoms. -/
@[expose] def StructValid : Blossom n → Prop
  | .leaf _ => True
  | .node w head tail =>
      2 ≤ tail.length ∧
      (∀ s : {x // x ∈ head :: tail}, StructValid s.val.sub) ∧
      (head :: tail).Pairwise (fun s₁ s₂ => Disjoint s₁.sub.verts s₂.sub.verts) ∧
      RingAligned (head :: tail) ∧
      OddSlotsMatched tail
termination_by b => sizeOf b
decreasing_by simpa only [Blossom.node.sizeOf_spec] using
  sizeOf_sub_lt_node_of_mem w head tail s.property

theorem structValid_leaf (v : Fin n) : (Blossom.leaf v).StructValid := by
  rw [StructValid]; trivial

theorem structValid_node_iff (w : ℕ) (head : BlossomSlot (Blossom n) n)
    (tail : List (BlossomSlot (Blossom n) n)) :
    (Blossom.node w head tail).StructValid ↔
      2 ≤ tail.length ∧
      (∀ s ∈ head :: tail, s.sub.StructValid) ∧
      (head :: tail).Pairwise (fun s₁ s₂ => Disjoint s₁.sub.verts s₂.sub.verts) ∧
      RingAligned (head :: tail) ∧
      OddSlotsMatched tail := by
  rw [StructValid]
  exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, fun s hs => h2 ⟨s, hs⟩, h3, h4, h5⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, fun s => h2 s.val s.property, h3, h4, h5⟩⟩

/-! ### Internal matching coverage and nested cut fullness -/

/-- Across a list of blossoms whose bases and internal matching endpoints each permute their vertex
lists, the bases together with all internal matching endpoints form a permutation of the
concatenated vertex lists. -/
theorem perm_bases_append_internalMatching {α : Type*} (f : α → Blossom n) {l : List α}
    (hval : ∀ x ∈ l,
      ((f x).base :: endpoints (f x).internalMatching).Perm (f x).verts.toList) :
    ((l.map fun x => (f x).base) ++
      endpoints (l.flatMap fun x => (f x).internalMatching)).Perm
      (l.flatMap fun x => (f x).verts.toList) := by
  have hend : endpoints (l.flatMap fun x => (f x).internalMatching) =
      l.flatMap fun x => endpoints (f x).internalMatching := by
    simp only [endpoints_eq_flatMap, List.flatMap_assoc]
  rw [hend]
  exact (List.map_append_flatMap_perm l (fun x => (f x).base)
    (fun x => endpoints (f x).internalMatching)).trans
    (List.Perm.flatMap_left l fun x hx => hval x hx)

/-- **Internal matching coverage**: for a structurally valid blossom `b`, its base together with
the endpoints of `b.internalMatching` form a permutation of `b.verts.toList`. -/
theorem endpoints_internalMatching_perm :
    ∀ {b : Blossom n}, b.StructValid →
      (b.base :: endpoints b.internalMatching).Perm b.verts.toList
  | .leaf v, _ => by simp [base_leaf, internalMatching_leaf, endpoints, verts_leaf]
  | .node w head tail, hb => by
    obtain ⟨_, hsub, hdisj, _, hodd⟩ := (structValid_node_iff w head tail).mp hb
    have hrec : ∀ s ∈ head :: tail,
        (s.sub.base :: endpoints s.sub.internalMatching).Perm s.sub.verts.toList := by
      intro s hs
      have hsz := sizeOf_sub_lt_node_of_mem w head tail hs
      exact endpoints_internalMatching_perm (hsub s hs)
    have h1 : (head.sub.base :: endpoints
        (((head :: tail).flatMap fun s => s.sub.internalMatching) ++ oddSlotEdges tail)).Perm
        (((head :: tail).map fun s => s.sub.base) ++
          endpoints ((head :: tail).flatMap fun s => s.sub.internalMatching)) := by
      rw [endpoints_append, endpoints_oddSlotEdges hodd]
      simp only [List.map_cons, List.cons_append]
      exact List.Perm.cons _ List.perm_append_comm
    rw [base_node, internalMatching_node, verts_node]
    have hflat_eq : ((head :: tail).flatMap fun s => s.sub.verts.toList) =
        (((head :: tail).map fun s => s.sub.verts).flatMap Finset.toList) := by
      rw [List.flatMap_map]
    exact (h1.trans (perm_bases_append_internalMatching BlossomSlot.sub hrec)).trans
      (hflat_eq ▸ Cslib.ForMathlib.Finset.perm_foldr_union_toList (List.pairwise_map.mpr hdisj))
termination_by b => sizeOf b
decreasing_by simpa only [Blossom.node.sizeOf_spec] using hsz

/-- Every structurally valid blossom has odd vertex cardinality (`2 * |internalMatching| + 1`). -/
theorem card_verts_eq_two_mul_internalMatching {b : Blossom n} (hb : b.StructValid) :
    b.verts.card = 2 * b.internalMatching.length + 1 := by
  have hlen := (endpoints_internalMatching_perm hb).length_eq
  rw [List.length_cons, length_endpoints, Finset.length_toList] at hlen
  omega

/-- Every structurally valid blossom has odd cardinality. -/
theorem odd_card_verts {b : Blossom n} (hb : b.StructValid) : Odd b.verts.card :=
  ⟨b.internalMatching.length, card_verts_eq_two_mul_internalMatching hb⟩

/-- Every structurally valid non-trivial blossom has at least `3` vertices. -/
theorem three_le_card_verts {w : ℕ} {head : BlossomSlot (Blossom n) n}
    {tail : List (BlossomSlot (Blossom n) n)} (hb : (Blossom.node w head tail).StructValid) :
    3 ≤ (Blossom.node w head tail).verts.card := by
  have hlen := ((structValid_node_iff w head tail).mp hb).1
  have hcard := card_verts_eq_two_mul_internalMatching hb
  match tail with
  | e₁ :: e₂ :: rest =>
    rw [internalMatching_node] at hcard
    simp only [oddSlotEdges, List.length_append, List.length_cons] at hcard
    omega
  | [] | [_] => simp at hlen

/-- Every cycle edge in `b.allEdges` connects two distinct vertices inside `b.verts`. -/
theorem mem_verts_of_mem_allEdges :
    ∀ {b : Blossom n}, b.StructValid → ∀ {e : Fin n × Fin n}, e ∈ b.allEdges →
      e.1 ∈ b.verts ∧ e.2 ∈ b.verts ∧ e.1 ≠ e.2
  | .leaf _, _, _, he => by rw [allEdges_leaf] at he; cases he
  | .node w head tail, hb, e, he => by
    obtain ⟨htail, hsub, hdisj, halign, _⟩ := (structValid_node_iff w head tail).mp hb
    rw [allEdges_node, List.mem_append] at he
    rcases he with he | he
    · obtain ⟨s, hs, hes⟩ := List.mem_flatMap.mp he
      have hsz := sizeOf_sub_lt_node_of_mem w head tail hs
      obtain ⟨h1, h2, hne⟩ := mem_verts_of_mem_allEdges (hsub s hs) hes
      exact ⟨mem_verts_node_iff.mpr ⟨s, hs, h1⟩,
        mem_verts_node_iff.mpr ⟨s, hs, h2⟩, hne⟩
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp he
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hs
      have ha := halign k hk
      have hne_idx : k ≠ (k + 1) % (head :: tail).length := by
        have hlen : 3 ≤ (head :: tail).length := by simp only [List.length_cons]; omega
        by_cases hlast : k + 1 < (head :: tail).length
        · rw [Nat.mod_eq_of_lt hlast]; omega
        · have : k + 1 = (head :: tail).length := by omega
          rw [this, Nat.mod_self]; omega
      have hk' : (k + 1) % (head :: tail).length < (head :: tail).length :=
        Nat.mod_lt _ (List.length_pos_of_ne_nil (List.cons_ne_nil head tail))
      have hdisj_k : Disjoint (head :: tail)[k].sub.verts
          (head :: tail)[(k + 1) % (head :: tail).length].sub.verts := by
        rcases Nat.lt_or_gt_of_ne hne_idx with hlt | hgt
        · exact List.pairwise_iff_getElem.mp hdisj k _ hk hk' hlt
        · exact (List.pairwise_iff_getElem.mp hdisj _ k hk' hk hgt).symm
      exact ⟨mem_verts_node_iff.mpr ⟨_, List.getElem_mem hk, ha.1⟩,
        mem_verts_node_iff.mpr ⟨_, List.getElem_mem hk', ha.2⟩,
        fun heq => by
          simp only [CycleEdge.toPair] at heq
          exact Finset.disjoint_left.mp hdisj_k ha.1 (heq ▸ ha.2)⟩
termination_by b => sizeOf b
decreasing_by simpa only [Blossom.node.sizeOf_spec] using hsz

private theorem card_verts_node (w : ℕ) (head : BlossomSlot (Blossom n) n)
    (tail : List (BlossomSlot (Blossom n) n))
    (hdisj : (head :: tail).Pairwise fun s₁ s₂ => Disjoint s₁.sub.verts s₂.sub.verts) :
    (Blossom.node w head tail).verts.card =
      ((head :: tail).map fun s => s.sub.verts.card).sum := by
  rw [verts_node]
  have hp : ((head :: tail).map fun s => s.sub.verts).Pairwise Disjoint :=
    List.pairwise_map.mpr hdisj
  simpa only [List.map_map, Function.comp_def] using
    Cslib.ForMathlib.Finset.card_foldr_union_of_pairwise hp

/-- Every structurally valid blossom satisfies `2 * nonTrivialCount + 1 ≤ verts.card`. -/
theorem two_mul_nonTrivialCount_le_card :
    ∀ {b : Blossom n}, b.StructValid → 2 * b.nonTrivialCount + 1 ≤ b.verts.card
  | .leaf v, _ => by
    rw [nonTrivialCount_leaf, verts_leaf]
    simp
  | .node w head tail, hb => by
    obtain ⟨htail, hsub, hdisj, _, _⟩ := (structValid_node_iff w head tail).mp hb
    have hnt := nonTrivialCount_node w head tail
    have hcard := card_verts_node w head tail hdisj
    have hih : ∀ s ∈ head :: tail, 2 * s.sub.nonTrivialCount + 1 ≤ s.sub.verts.card :=
      fun s hs => by
      have hsz := sizeOf_sub_lt_node_of_mem w head tail hs
      exact two_mul_nonTrivialCount_le_card (hsub s hs)
    have hsum : ((head :: tail).map fun s => 2 * s.sub.nonTrivialCount + 1).sum ≤
        ((head :: tail).map fun s => s.sub.verts.card).sum :=
      List.sum_le_sum hih
    have hlin : ((head :: tail).map fun s => 2 * s.sub.nonTrivialCount + 1).sum =
        2 * ((head :: tail).map fun s => s.sub.nonTrivialCount).sum + (head :: tail).length := by
      rw [List.sum_map_add, List.sum_map_mul_left, List.map_const', List.sum_replicate_nat,
        mul_one]
    rw [hnt, hcard]
    simp only [List.length_cons] at hlin
    omega
termination_by b => sizeOf b
decreasing_by simpa only [Blossom.node.sizeOf_spec] using hsz

private theorem treeSize_eq_card_add_nonTrivialCount :
    ∀ {b : Blossom n}, b.StructValid → b.treeSize = b.verts.card + b.nonTrivialCount
  | .leaf v, _ => by
    simp [treeSize, verts_leaf, nonTrivialCount_leaf]
  | .node w head tail, hb => by
    obtain ⟨_, hsub_val, hdisj, _, _⟩ := (structValid_node_iff w head tail).mp hb
    rw [treeSize_node, nonTrivialCount_node, card_verts_node w head tail hdisj]
    have hcongr : ((head :: tail).map fun s => s.sub.treeSize) =
        ((head :: tail).map fun s => s.sub.verts.card + s.sub.nonTrivialCount) :=
      List.map_congr_left fun s hs => by
        have hsz := sizeOf_sub_lt_node_of_mem w head tail hs
        exact treeSize_eq_card_add_nonTrivialCount (hsub_val s hs)
    rw [hcongr, List.sum_map_add]
    omega
termination_by b => sizeOf b
decreasing_by simpa only [Blossom.node.sizeOf_spec] using hsz

/-- Every structurally valid blossom has total tree size at most `2 * verts.card`. -/
theorem treeSize_le_two_mul_card {b : Blossom n} (hb : b.StructValid) :
    b.treeSize ≤ 2 * b.verts.card := by
  have hnt := two_mul_nonTrivialCount_le_card hb
  have hts := treeSize_eq_card_add_nonTrivialCount hb
  omega

/-- Every entry in `b.oddSetEntries` has odd vertex cardinality. -/
theorem odd_card_of_mem_oddSetEntries :
    ∀ {b : Blossom n}, b.StructValid → ∀ p ∈ b.oddSetEntries, Odd p.1.card
  | .leaf _, _, _, hp => by rw [oddSetEntries_leaf] at hp; cases hp
  | .node w head tail, hb, p, hp => by
    rw [oddSetEntries_node, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact odd_card_verts hb
    · rw [List.mem_flatMap] at hp
      obtain ⟨s, hs, hsp⟩ := hp
      have hsz := sizeOf_sub_lt_node_of_mem w head tail hs
      exact odd_card_of_mem_oddSetEntries
        (((structValid_node_iff w head tail).mp hb).2.1 s hs) p hsp
termination_by b => sizeOf b
decreasing_by simpa only [Blossom.node.sizeOf_spec] using hsz

/-- Convert `b.oddSetEntries` into a list of verified `OddSet n` values. -/
@[expose] def toOddSets (b : Blossom n) (hb : b.StructValid) : List (OddSet n) :=
  b.oddSetEntries.attach.map fun ⟨p, hp⟩ =>
    ⟨p.1, p.2, odd_card_of_mem_oddSetEntries hb p hp⟩

theorem toOddSets_verts_weight (b : Blossom n) (hb : b.StructValid) :
    (b.toOddSets hb).map (fun B => (B.verts, B.weight)) = b.oddSetEntries := by
  simp only [toOddSets, List.map_map, Function.comp_def, Prod.mk.eta]
  rw [List.map_attach_eq_pmap, List.pmap_eq_map, List.map_id']

/-- Every nested odd set in `b.oddSetEntries` is a subset of `b.verts`. -/
theorem subset_verts_of_mem_oddSetEntries :
    ∀ {b : Blossom n} {p : Finset (Fin n) × ℕ}, p ∈ b.oddSetEntries → p.1 ⊆ b.verts
  | .leaf _, _, hp => by rw [oddSetEntries_leaf] at hp; cases hp
  | .node w head tail, p, hp => by
    rw [oddSetEntries_node, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact Finset.Subset.refl _
    · rw [List.mem_flatMap] at hp
      obtain ⟨s, hs, hsp⟩ := hp
      have hsz := sizeOf_sub_lt_node_of_mem w head tail hs
      have hsub := subset_verts_of_mem_oddSetEntries hsp
      intro v hv
      exact mem_verts_node_iff.mpr ⟨s, hs, hsub hv⟩
termination_by b => sizeOf b
decreasing_by simpa only [Blossom.node.sizeOf_spec] using hsz

/-- Every nested odd set in `b.toOddSets hb` is a subset of `b.verts`. -/
theorem subset_verts_of_mem_toOddSets {b : Blossom n} (hb : b.StructValid) {B : OddSet n}
    (hB : B ∈ b.toOddSets hb) : B.verts ⊆ b.verts := by
  simp only [toOddSets, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hB
  obtain ⟨p, hp, rfl⟩ := hB
  exact subset_verts_of_mem_oddSetEntries hp

/-- Every internal matching edge of `b` has both endpoints inside `b.verts`. -/
theorem mem_sym2_of_mem_internalMatching {b : Blossom n} (hb : b.StructValid)
    {e : Fin n × Fin n} (he : e ∈ b.internalMatching) :
    s(e.1, e.2) ∈ b.verts.sym2 := by
  have hperm := endpoints_internalMatching_perm hb
  have h1 : e.1 ∈ b.verts := Finset.mem_toList.mp <| hperm.subset <|
    List.mem_cons_of_mem _ (mem_endpoints.mpr ⟨e, he, Or.inl rfl⟩)
  have h2 : e.2 ∈ b.verts := Finset.mem_toList.mp <| hperm.subset <|
    List.mem_cons_of_mem _ (mem_endpoints.mpr ⟨e, he, Or.inr rfl⟩)
  exact Finset.mk_mem_sym2_iff.mpr ⟨h1, h2⟩

/-- **Cut fullness**: if a perfect matching `M` on `Fin n` contains `b.internalMatching` as a
sub-permutation, then `M` crosses `b.verts` exactly once. -/
theorem countP_crossesCut_eq_one_of_subperm {b : Blossom n} (hb : b.StructValid)
    {M : List (Fin n × Fin n)} (hM : (endpoints M).Perm (List.finRange n))
    (hsub : b.internalMatching.Subperm M) :
    M.countP (fun e => SimpleGraph.crossesCut b.verts s(e.1, e.2)) = 1 := by
  have hcard := card_verts_eq_two_mul_internalMatching hb
  have hge : b.internalMatching.length ≤
      M.countP (fun e => decide (s(e.1, e.2) ∈ b.verts.sym2)) := by
    obtain ⟨M', hperm, hsublist⟩ := hsub
    have hcount_eq : M'.countP (fun e => decide (s(e.1, e.2) ∈ b.verts.sym2)) =
        b.internalMatching.length := by
      rw [hperm.countP_eq]
      exact List.countP_eq_length.mpr fun e he =>
        decide_eq_true (mem_sym2_of_mem_internalMatching hb he)
    rw [← hcount_eq]
    exact hsublist.countP_le
  have hcut := card_eq_two_mul_inside_add_cut hM b.verts
  have hpos := one_le_countP_crossesCut hM (odd_card_verts hb)
  omega

/-- Every nested odd set in `b.oddSetEntries` has its own `internalMatching` contained in
`b.internalMatching` as a sub-permutation. -/
theorem subperm_internalMatching_of_mem_oddSetEntries :
    ∀ {b : Blossom n}, b.StructValid → ∀ p ∈ b.oddSetEntries,
      ∃ sub : Blossom n, sub.StructValid ∧ sub.verts = p.1 ∧
        sub.internalMatching.Subperm b.internalMatching
  | .leaf _, _, _, hp => by rw [oddSetEntries_leaf] at hp; cases hp
  | .node w head tail, hb, p, hp => by
    rw [oddSetEntries_node, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨.node w head tail, hb, rfl, List.Subperm.refl _⟩
    · rw [List.mem_flatMap] at hp
      obtain ⟨s, hs, hsp⟩ := hp
      have hsz := sizeOf_sub_lt_node_of_mem w head tail hs
      obtain ⟨sub, hsubv, hverts, hsubp⟩ :=
        subperm_internalMatching_of_mem_oddSetEntries
          (((structValid_node_iff w head tail).mp hb).2.1 s hs) p hsp
      rw [internalMatching_node]
      have hfm : s.sub.internalMatching.Subperm
          ((head :: tail).flatMap fun t => t.sub.internalMatching) := by
        obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hs
        rw [hl, List.flatMap_append, List.flatMap_cons]
        exact ((List.sublist_append_left _ _).trans (List.sublist_append_right _ _)).subperm
      exact ⟨sub, hsubv, hverts, (hsubp.trans hfm).trans (List.sublist_append_left _ _).subperm⟩
termination_by b => sizeOf b
decreasing_by simpa only [Blossom.node.sizeOf_spec] using hsz

/-- **Nested cut fullness**: if a perfect matching `M` on `Fin n` contains `b.internalMatching`
as a sub-permutation, then `M` crosses every nested odd set in `b.toOddSets hb` exactly once. -/
theorem countP_crossesCut_eq_one_of_extends {b : Blossom n} (hb : b.StructValid)
    {M : List (Fin n × Fin n)} (hM : (endpoints M).Perm (List.finRange n))
    (hsub : b.internalMatching.Subperm M) {B : OddSet n} (hB : B ∈ b.toOddSets hb) :
    M.countP (fun e => SimpleGraph.crossesCut B.verts s(e.1, e.2)) = 1 := by
  simp only [toOddSets, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hB
  obtain ⟨p, hp, rfl⟩ := hB
  obtain ⟨sub, hsubv, hverts, hsp⟩ := subperm_internalMatching_of_mem_oddSetEntries hb p hp
  dsimp only
  rw [← hverts]
  exact countP_crossesCut_eq_one_of_subperm hsubv hM (hsp.trans hsub)

/-! ### Cycle reversal and base rerooting (path lifting) -/

/-- Reverse a non-empty cycle `ring`, keeping slot `0`'s sub-blossom at index `0` and reversing
every connecting edge `(u, v) ↦ (v, u)`. -/
@[expose] def reverseRing (ring : List (BlossomSlot (Blossom n) n)) :
    List (BlossomSlot (Blossom n) n) :=
  if h : ring.length = 0 then []
  else
    let L := ring.length
    (List.finRange L).map fun idx =>
      let orig := ring[(L - idx.val) % L]'(Nat.mod_lt _ (by omega))
      let prev := ring[(L - idx.val - 1) % L]'(Nat.mod_lt _ (by omega))
      ⟨orig.sub, ⟨prev.edge.nextEntry, prev.edge.exitVert⟩⟩

/-- `reverseRing` preserves the length of a slot ring. -/
theorem length_reverseRing (ring : List (BlossomSlot (Blossom n) n)) :
    (reverseRing ring).length = ring.length := by
  unfold reverseRing
  split_ifs with h
  · simp [h]
  · simp

/-- Indexing formula for `reverseRing`. -/
theorem getElem_reverseRing {ring : List (BlossomSlot (Blossom n) n)} (i : ℕ)
    (hi : i < (reverseRing ring).length) :
    (reverseRing ring)[i] =
      let L := ring.length
      let orig := ring[(L - i) % L]'(Nat.mod_lt _ (by rw [length_reverseRing] at hi; omega))
      let prev := ring[(L - i - 1) % L]'(Nat.mod_lt _ (by rw [length_reverseRing] at hi; omega))
      ⟨orig.sub, ⟨prev.edge.nextEntry, prev.edge.exitVert⟩⟩ := by
  have hne : ring.length ≠ 0 := by rw [length_reverseRing] at hi; omega
  simp [reverseRing, hne]

/-- `reverseRing` permutes the sub-blossoms of a slot ring. -/
theorem map_sub_reverseRing_perm (ring : List (BlossomSlot (Blossom n) n)) :
    ((reverseRing ring).map BlossomSlot.sub).Perm (ring.map BlossomSlot.sub) := by
  by_cases h0 : ring.length = 0
  · obtain rfl : ring = [] := List.eq_nil_of_length_eq_zero h0
    simp [reverseRing]
  · have hpos : 0 < ring.length := Nat.pos_of_ne_zero h0
    set L := ring.length
    let f : Fin L → Fin L := fun idx => ⟨(L - idx.val) % L, Nat.mod_lt _ hpos⟩
    have hf_inv : ∀ x : Fin L, f (f x) = x := by
      intro ⟨x, hx⟩
      apply Fin.ext
      change (L - (L - x) % L) % L = x
      rcases Nat.eq_zero_or_pos x with rfl | hxpos
      · simp [Nat.mod_self]
      · rw [Nat.mod_eq_of_lt (by omega : L - x < L), show L - (L - x) = x by omega,
          Nat.mod_eq_of_lt hx]
    have hf_inj : Function.Injective f := fun a b h => by
      have := congrArg f h; rwa [hf_inv, hf_inv] at this
    have hperm_fin : ((List.finRange L).map f).Perm (List.finRange L) := by
      refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange L).map hf_inj)
        (List.nodup_finRange L)).mpr fun x => ?_
      simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
      exact ⟨f x, hf_inv x⟩
    have h1 : (reverseRing ring).map BlossomSlot.sub =
        ((List.finRange L).map f).map fun i => ring[i.val].sub := by
      simp [reverseRing, h0, List.map_map, Function.comp_def, f, L]
    have h2 : ((List.finRange L).map fun i => ring[i.val].sub) = ring.map BlossomSlot.sub := by
      rw [List.ext_getElem_iff]; simp [L]
    rw [h1, ← h2]
    exact hperm_fin.map _

/-- `reverseRing` preserves ring alignment `RingAligned`. -/
theorem reverseRing_ringAligned {ring : List (BlossomSlot (Blossom n) n)}
    (h : RingAligned ring) : RingAligned (reverseRing ring) := by
  intro i hi
  have hlen : (reverseRing ring).length = ring.length := length_reverseRing ring
  have hi' : i < ring.length := hlen ▸ hi
  rw [getElem_reverseRing i hi, getElem_reverseRing ((i + 1) % (reverseRing ring).length)
    (Nat.mod_lt _ (by omega))]
  have ha := h ((ring.length - i - 1) % ring.length) (Nat.mod_lt _ (by omega))
  have hmod1 : ((ring.length - i - 1) % ring.length + 1) % ring.length =
      (ring.length - i) % ring.length := by
    rw [Nat.mod_eq_of_lt (by omega : ring.length - i - 1 < ring.length),
      show ring.length - i - 1 + 1 = ring.length - i by omega]
  have hmod2 : (ring.length - (i + 1) % ring.length) % ring.length =
      (ring.length - i - 1) % ring.length := by
    by_cases hlast : i + 1 = ring.length
    · rw [hlast, Nat.mod_self, Nat.sub_zero, Nat.mod_self,
        show ring.length - i - 1 = 0 by omega, Nat.zero_mod]
    · rw [Nat.mod_eq_of_lt (by omega : i + 1 < ring.length),
        show ring.length - (i + 1) = ring.length - i - 1 by omega]
  exact ⟨by simpa only [hmod1] using ha.2, by simpa only [hlen, hmod2] using ha.1⟩

/-- In a pairwise-disjoint slot ring, reversing maps a nonzero-index slot `i` containing `w` to
`ring.length - i`. -/
theorem findIdx_reverseRing_eq {ring : List (BlossomSlot (Blossom n) n)}
    (hdisj : ring.Pairwise fun s₁ s₂ => Disjoint s₁.sub.verts s₂.sub.verts)
    {w : Fin n} (hw : ∃ s ∈ ring, w ∈ s.sub.verts)
    (hi_ne : (ring.findIdx fun s => decide (w ∈ s.sub.verts)) ≠ 0) :
    (reverseRing ring).findIdx (fun s => decide (w ∈ s.sub.verts)) =
      ring.length - (ring.findIdx fun s => decide (w ∈ s.sub.verts)) := by
  set L := ring.length
  set i := ring.findIdx fun s => decide (w ∈ s.sub.verts)
  have hi_lt : i < L := List.findIdx_lt_length_of_exists <| by
    obtain ⟨s, hs, hws⟩ := hw; exact ⟨s, hs, decide_eq_true hws⟩
  have hpos : 0 < L := by omega
  have hwi : w ∈ (ring[i]'hi_lt).sub.verts := of_decide_eq_true (List.findIdx_getElem (w := hi_lt))
  set j := L - i
  have hj_lt : j < (reverseRing ring).length := by rw [length_reverseRing]; omega
  have hwj : w ∈ ((reverseRing ring)[j]'hj_lt).sub.verts := by
    rw [getElem_reverseRing j hj_lt]
    have hmod : (L - j) % L = i := by
      rw [show L - j = i by omega, Nat.mod_eq_of_lt hi_lt]
    simpa only [L, hmod] using hwi
  set k := (reverseRing ring).findIdx fun s => decide (w ∈ s.sub.verts)
  have hk_lt : k < (reverseRing ring).length := List.findIdx_lt_length_of_exists
    ⟨(reverseRing ring)[j]'hj_lt, List.getElem_mem hj_lt, decide_eq_true hwj⟩
  have hwk : w ∈ ((reverseRing ring)[k]'hk_lt).sub.verts :=
    of_decide_eq_true (List.findIdx_getElem (w := hk_lt))
  have hk_orig : (L - k) % L = i := by
    rw [getElem_reverseRing k hk_lt] at hwk
    have hlt_m : (L - k) % L < L := Nat.mod_lt _ hpos
    by_contra hneq
    rcases lt_or_gt_of_ne hneq with hlt | hgt
    · exact Finset.disjoint_left.mp
        ((List.pairwise_iff_getElem.mp hdisj) _ i hlt_m hi_lt hlt) hwk hwi
    · exact Finset.disjoint_left.mp
        ((List.pairwise_iff_getElem.mp hdisj) i _ hi_lt hlt_m hgt) hwi hwk
  have hkL : k < L := by rwa [length_reverseRing] at hk_lt
  have hk_ne0 : k ≠ 0 := by
    intro h0k
    rw [h0k, Nat.sub_zero, Nat.mod_self] at hk_orig
    exact hi_ne hk_orig.symm
  rw [Nat.mod_eq_of_lt (by omega : L - k < L)] at hk_orig
  omega

/-- Characterization of `OddSlotsMatched l` by even length and base alignment on each `(2k, 2k+1)`
slot pair. -/
theorem oddSlotsMatched_iff_getElem {l : List (BlossomSlot (Blossom n) n)} :
    OddSlotsMatched l ↔
      Even l.length ∧
      ∀ (k : ℕ) (hk : 2 * k + 1 < l.length),
        l[2 * k].edge.exitVert = l[2 * k].sub.base ∧
        l[2 * k].edge.nextEntry = l[2 * k + 1].sub.base := by
  fun_induction OddSlotsMatched l with
  | case1 => simp
  | case2 =>
    simp only [List.length_singleton, false_iff, not_and]
    intro hev; exact absurd hev (by decide)
  | case3 e₁ e₂ rest ih =>
    rw [ih]
    constructor
    · rintro ⟨h1, h2, ⟨k, hk⟩, hall⟩
      refine ⟨⟨k + 1, by simp [hk]; omega⟩, fun j hj => ?_⟩
      cases j with
      | zero => exact ⟨h1, h2⟩
      | succ j =>
        have hj' : 2 * j + 1 < rest.length := by simp at hj; omega
        simpa only [show 2 * (j + 1) = 2 * j + 2 by omega,
          show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, List.getElem_cons_succ] using hall j hj'
    · rintro ⟨⟨k, hk⟩, hall⟩
      have h0 := hall 0 (by simp)
      refine ⟨h0.1, h0.2, ⟨k - 1, by simp at hk; omega⟩, fun j hj => ?_⟩
      have hj' : 2 * (j + 1) + 1 < (e₁ :: e₂ :: rest).length := by simp; omega
      simpa only [show 2 * (j + 1) = 2 * j + 2 by omega,
        show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, List.getElem_cons_succ] using
          hall (j + 1) hj'

private theorem reverseRing_oddSlotsMatched {head : BlossomSlot (Blossom n) n}
    {tail : List (BlossomSlot (Blossom n) n)} (hodd : OddSlotsMatched tail) :
    OddSlotsMatched (reverseRing (head :: tail)).tail := by
  obtain ⟨⟨q, hq⟩, hall⟩ := oddSlotsMatched_iff_getElem.mp hodd
  have hL : (head :: tail).length = 2 * q + 1 := by simp; omega
  have hrev_len : (reverseRing (head :: tail)).length = 2 * q + 1 := by
    rw [length_reverseRing, hL]
  have htail_len : (reverseRing (head :: tail)).tail.length = 2 * q := by
    rw [List.length_tail, hrev_len]; omega
  rw [oddSlotsMatched_iff_getElem]
  refine ⟨⟨q, by omega⟩, fun k hk => ?_⟩
  rw [htail_len] at hk
  have hk_lt : 2 * k + 1 < (reverseRing (head :: tail)).length := by omega
  have hk2_lt : 2 * k + 2 < (reverseRing (head :: tail)).length := by omega
  rw [List.getElem_tail, List.getElem_tail, getElem_reverseRing (2 * k + 1) hk_lt,
    getElem_reverseRing (2 * k + 2) hk2_lt]
  set r := q - 1 - k
  have hr : 2 * r + 1 < tail.length := by omega
  have hpair := hall r hr
  have hi1 : ((head :: tail).length - (2 * k + 1)) % (head :: tail).length = 2 * r + 2 := by
    rw [hL, show 2 * q + 1 - (2 * k + 1) = 2 * r + 2 by omega, Nat.mod_eq_of_lt (by omega)]
  have hi2 : ((head :: tail).length - (2 * k + 1) - 1) % (head :: tail).length = 2 * r + 1 := by
    rw [hL, show 2 * q + 1 - (2 * k + 1) - 1 = 2 * r + 1 by omega, Nat.mod_eq_of_lt (by omega)]
  have hi3 : ((head :: tail).length - (2 * k + 2)) % (head :: tail).length = 2 * r + 1 := by
    rw [hL, show 2 * q + 1 - (2 * k + 2) = 2 * r + 1 by omega, Nat.mod_eq_of_lt (by omega)]
  simp only [hi1, hi2, hi3, List.getElem_cons_succ]
  exact ⟨hpair.2, hpair.1⟩

private theorem mem_map_edge_reverseRing {ring : List (BlossomSlot (Blossom n) n)}
    {x : Fin n × Fin n} (hx : x ∈ (reverseRing ring).map fun s => s.edge.toPair) :
    (x.2, x.1) ∈ ring.map fun s => s.edge.toPair := by
  by_cases h0 : ring.length = 0
  · simp [reverseRing, h0] at hx
  · simp only [reverseRing, h0, ↓reduceDIte, List.map_map, List.mem_map, List.mem_finRange,
      true_and, Function.comp_def, CycleEdge.toPair] at hx
    obtain ⟨idx, rfl⟩ := hx
    exact List.mem_map.mpr ⟨ring[(ring.length - idx.val - 1) % ring.length]'(
      Nat.mod_lt _ (Nat.pos_of_ne_zero h0)), List.getElem_mem _, rfl⟩

/-- Reroot consecutive pairs `[e₀, e₁, e₂, e₃, …]` in an even-length prefix so each pair's first
slot's edge aligns with the rerooted bases of `e_{2r}` and `e_{2r+1}`. -/
@[expose] def rerootEvenPrefix (rf : Blossom n → Fin n → Blossom n) :
    List (BlossomSlot (Blossom n) n) → List (BlossomSlot (Blossom n) n)
  | e₁ :: e₂ :: rest =>
      ⟨rf e₁.sub e₁.edge.exitVert, e₁.edge⟩ ::
      ⟨rf e₂.sub e₁.edge.nextEntry, e₂.edge⟩ ::
      rerootEvenPrefix rf rest
  | rest => rest

/-- Shift the base of a blossom `b` to any vertex `w ∈ b.verts` by alternating along the odd
cycle and recursing into the affected sub-blossoms. When `w ∉ b.verts`, `b.reroot w = b`. -/
@[expose] def reroot : Blossom n → Fin n → Blossom n
  | .leaf v, _ => .leaf v
  | .node weight head tail, w =>
      let ring := head :: tail
      let idx := ring.findIdx fun s => decide (w ∈ s.sub.verts)
      let aligned := if idx % 2 = 0 then ring else reverseRing ring
      let j := if idx % 2 = 0 then idx
        else if idx < ring.length then ring.length - idx else ring.length
      let pref := aligned.take j
      let rest := aligned.drop j
      match rest with
      | [] => .node weight head tail
      | pivot :: suff =>
          let rf : Blossom n → Fin n → Blossom n := fun sub target =>
            if _h : sub.treeSize < (Blossom.node weight head tail).treeSize then
              reroot sub target
            else sub
          let newHead : BlossomSlot (Blossom n) n := ⟨rf pivot.sub w, pivot.edge⟩
          let newTail : List (BlossomSlot (Blossom n) n) := suff ++ rerootEvenPrefix rf pref
          .node weight newHead newTail
termination_by b => b.treeSize
decreasing_by exact _h

/-! ### Unconditional invariance and base shifting of `reroot` -/

private theorem reroot_aligned_perm_and_lt (w : ℕ) (head : BlossomSlot (Blossom n) n)
    (tail : List (BlossomSlot (Blossom n) n)) (idx : ℕ) :
    let aligned := if idx % 2 = 0 then head :: tail else reverseRing (head :: tail)
    (aligned.map BlossomSlot.sub).Perm ((head :: tail).map BlossomSlot.sub) ∧
    ∀ s ∈ aligned, s.sub.treeSize < (Blossom.node w head tail).treeSize := by
  intro aligned
  have hperm : (aligned.map BlossomSlot.sub).Perm ((head :: tail).map BlossomSlot.sub) := by
    dsimp only [aligned]
    split_ifs
    · exact .refl _
    · exact map_sub_reverseRing_perm (head :: tail)
  refine ⟨hperm, fun s hs => ?_⟩
  obtain ⟨u, hu, hus⟩ := List.mem_map.mp (hperm.subset (List.mem_map_of_mem hs))
  exact hus ▸ treeSize_sub_lt_node_of_mem w head tail hu

private theorem map_edge_rerootEvenPrefix (rf : Blossom n → Fin n → Blossom n) :
    ∀ l : List (BlossomSlot (Blossom n) n),
      (rerootEvenPrefix rf l).map BlossomSlot.edge = l.map BlossomSlot.edge
  | _ :: _ :: rest => by simp [rerootEvenPrefix, map_edge_rerootEvenPrefix]
  | [] | [_] => rfl

private theorem map_verts_edge_rerootEvenPrefix {rf : Blossom n → Fin n → Blossom n} :
    ∀ {l : List (BlossomSlot (Blossom n) n)},
      (∀ s ∈ l, ∀ t, (rf s.sub t).verts = s.sub.verts) →
      (rerootEvenPrefix rf l).map (fun s => (s.sub.verts, s.edge)) =
        l.map (fun s => (s.sub.verts, s.edge))
  | e₁ :: e₂ :: rest, h => by
    simp only [rerootEvenPrefix, List.map_cons, h e₁ List.mem_cons_self,
      h e₂ (List.mem_cons_of_mem _ List.mem_cons_self),
      map_verts_edge_rerootEvenPrefix fun s hs =>
        h s (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs))]
  | [], _ => rfl
  | [_], _ => rfl

/-- Rerooting unconditionally preserves the blossom's vertex set. -/
theorem verts_reroot : ∀ (b : Blossom n) (w : Fin n), (b.reroot w).verts = b.verts
  | .leaf _, _ => by simp [reroot]
  | .node weight head tail, w => by
    rw [reroot]
    dsimp only
    set idx := (head :: tail).findIdx fun s => decide (w ∈ s.sub.verts)
    set aligned := if idx % 2 = 0 then head :: tail else reverseRing (head :: tail)
    obtain ⟨hperm_al, hlt_al⟩ := reroot_aligned_perm_and_lt weight head tail idx
    set j := if idx % 2 = 0 then idx
      else if idx < (head :: tail).length then (head :: tail).length - idx
      else (head :: tail).length
    cases hrest : aligned.drop j with
    | nil => rfl
    | cons pivot suff =>
      have hrot : (pivot :: (suff ++ aligned.take j)).Perm aligned := by
        rw [← List.cons_append, ← hrest]
        exact List.perm_append_comm.trans (List.Perm.of_eq (List.take_append_drop j aligned))
      have hrf_v : ∀ s ∈ aligned, ∀ t,
          (if _h : s.sub.treeSize < (Blossom.node weight head tail).treeSize then
            s.sub.reroot t else s.sub).verts = s.sub.verts := fun s hs t => by
        have hsz := hlt_al s hs
        simpa only [dite_eq_left hsz] using verts_reroot s.sub t
      have hmv_pref := congrArg (List.map Prod.fst) <|
        map_verts_edge_rerootEvenPrefix
          (rf := fun sub target =>
            if _h : sub.treeSize < (Blossom.node weight head tail).treeSize then
              sub.reroot target else sub)
          (l := aligned.take j)
          (fun s hs => hrf_v s (List.mem_of_mem_take hs))
      simp only [List.map_map, Function.comp_def] at hmv_pref
      have hvp : ((pivot :: (suff ++ aligned.take j)).map fun s => s.sub.verts).Perm
          ((head :: tail).map fun s => s.sub.verts) := by
        simpa only [List.map_map, Function.comp_def] using ((hrot.map _).trans hperm_al).map verts
      rw [verts_node, verts_node]
      simp only [List.map_cons, List.map_append, hrf_v pivot (hrot.subset List.mem_cons_self) w,
        hmv_pref]
      ext v
      simp only [mem_foldr_union_iff]
      exact ⟨fun ⟨s, hs, hv⟩ => ⟨s, hvp.subset (by simpa using hs), hv⟩,
        fun ⟨s, hs, hv⟩ => ⟨s, by simpa using hvp.symm.subset hs, hv⟩⟩
termination_by b => b.treeSize
decreasing_by exact hsz

private theorem oddSetEntries_rerootEvenPrefix_perm {rf : Blossom n → Fin n → Blossom n} :
    ∀ {l : List (BlossomSlot (Blossom n) n)},
      (∀ s ∈ l, ∀ t, (rf s.sub t).oddSetEntries.Perm s.sub.oddSetEntries) →
      ((rerootEvenPrefix rf l).flatMap fun s => s.sub.oddSetEntries).Perm
        (l.flatMap fun s => s.sub.oddSetEntries)
  | e₁ :: e₂ :: rest, h => by
    simp only [rerootEvenPrefix, List.flatMap_cons]
    exact (h e₁ List.mem_cons_self _).append
      ((h e₂ (List.mem_cons_of_mem _ List.mem_cons_self) _).append
        (oddSetEntries_rerootEvenPrefix_perm fun s hs =>
          h s (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs))))
  | [], _ => .nil
  | [_], _ => .refl _

/-- Rerooting unconditionally preserves the multiset of odd-cut duals carried by `b`. -/
theorem oddSetEntries_reroot_perm :
    ∀ (b : Blossom n) (w : Fin n), (b.reroot w).oddSetEntries.Perm b.oddSetEntries
  | .leaf _, _ => by simp [reroot]
  | .node weight head tail, w => by
    have hveq := verts_reroot (Blossom.node weight head tail) w
    rw [reroot] at hveq ⊢
    dsimp only at hveq ⊢
    set idx := (head :: tail).findIdx fun s => decide (w ∈ s.sub.verts)
    set aligned := if idx % 2 = 0 then head :: tail else reverseRing (head :: tail)
    obtain ⟨hperm_al, hlt_al⟩ := reroot_aligned_perm_and_lt weight head tail idx
    set j := if idx % 2 = 0 then idx
      else if idx < (head :: tail).length then (head :: tail).length - idx
      else (head :: tail).length
    cases hrest : aligned.drop j with
    | nil => exact .refl _
    | cons pivot suff =>
      rw [hrest] at hveq
      have hrot : (pivot :: (suff ++ aligned.take j)).Perm aligned := by
        rw [← List.cons_append, ← hrest]
        exact List.perm_append_comm.trans (List.Perm.of_eq (List.take_append_drop j aligned))
      have hrf_p : ∀ s ∈ aligned, ∀ t,
          (if _h : s.sub.treeSize < (Blossom.node weight head tail).treeSize then
            s.sub.reroot t else s.sub).oddSetEntries.Perm s.sub.oddSetEntries := fun s hs t => by
        have hsz := hlt_al s hs
        simpa only [dite_eq_left hsz] using oddSetEntries_reroot_perm s.sub t
      rw [oddSetEntries_node, oddSetEntries_node, hveq]
      refine List.Perm.cons _ (List.Perm.trans ?_ (by
        simpa only [List.flatMap_map, Function.comp_def] using
          ((hrot.map _).trans hperm_al).flatMap_right oddSetEntries))
      simp only [List.flatMap_cons, List.flatMap_append]
      exact (hrf_p pivot (hrot.subset List.mem_cons_self) w).append
        ((oddSetEntries_rerootEvenPrefix_perm fun s hs =>
          hrf_p s (List.mem_of_mem_take hs)).append_left _)
termination_by b => b.treeSize
decreasing_by exact hsz

private theorem allEdges_rerootEvenPrefix_symm {rf : Blossom n → Fin n → Blossom n}
    {P : Fin n × Fin n → Prop} :
    ∀ {l : List (BlossomSlot (Blossom n) n)},
      (∀ s ∈ l, ∀ e ∈ s.sub.allEdges, P e) →
      (∀ s ∈ l, ∀ t, ∀ e ∈ (rf s.sub t).allEdges, P e) →
      ∀ e ∈ (rerootEvenPrefix rf l).flatMap fun s => s.sub.allEdges, P e
  | e₁ :: e₂ :: rest, hself, h, e, he => by
    simp only [rerootEvenPrefix, List.flatMap_cons, List.mem_append] at he
    rcases he with he | he | he
    · exact h e₁ List.mem_cons_self _ e he
    · exact h e₂ (List.mem_cons_of_mem _ List.mem_cons_self) _ e he
    · exact allEdges_rerootEvenPrefix_symm
        (fun s hs => hself s (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs)))
        (fun s hs => h s (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs))) e he
  | [], _, _, _, he => by cases he
  | [s], hself, _, e, he => by
    simp only [rerootEvenPrefix, List.flatMap_cons, List.flatMap_nil, List.append_nil] at he
    exact hself s List.mem_cons_self e he

/-- Rerooting unconditionally preserves any symmetric edge property (such as dual tightness) on
`b.allEdges`. -/
theorem allEdges_reroot_symm :
    ∀ (b : Blossom n) (w : Fin n) {P : Fin n × Fin n → Prop},
      (∀ u v, P (u, v) → P (v, u)) → (∀ e ∈ b.allEdges, P e) →
      ∀ e ∈ (b.reroot w).allEdges, P e
  | .leaf _, _, _, _, hP, e, he => by simp only [reroot] at he; exact hP e he
  | .node weight head tail, w, P, hsymm, hP, e, he => by
    rw [reroot] at he
    dsimp only at he
    set idx := (head :: tail).findIdx fun s => decide (w ∈ s.sub.verts)
    set aligned := if idx % 2 = 0 then head :: tail else reverseRing (head :: tail)
    obtain ⟨hperm_al, hlt_al⟩ := reroot_aligned_perm_and_lt weight head tail idx
    set j := if idx % 2 = 0 then idx
      else if idx < (head :: tail).length then (head :: tail).length - idx
      else (head :: tail).length
    have hal_edges : ∀ x ∈ aligned.map (fun s => s.edge.toPair), P x := fun x hx => by
      dsimp only [aligned] at hx
      split_ifs at hx
      · exact hP x (by rw [allEdges_node]; exact List.mem_append_right _ hx)
      · exact hsymm x.2 x.1 (hP (x.2, x.1)
          (by rw [allEdges_node]; exact List.mem_append_right _ (mem_map_edge_reverseRing hx)))
    have hsub_P : ∀ s ∈ aligned, ∀ x ∈ s.sub.allEdges, P x := fun s hs x hx => by
      obtain ⟨u, hu, hus⟩ := List.mem_map.mp (hperm_al.subset (List.mem_map_of_mem hs))
      exact hP x (by
        rw [allEdges_node]; exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨u, hu, hus ▸ hx⟩))
    cases hrest : aligned.drop j with
    | nil => rw [hrest] at he; exact hP e he
    | cons pivot suff =>
      rw [hrest, allEdges_node, List.mem_append] at he
      have hrot : (pivot :: (suff ++ aligned.take j)).Perm aligned := by
        rw [← List.cons_append, ← hrest]
        exact List.perm_append_comm.trans (List.Perm.of_eq (List.take_append_drop j aligned))
      have hrf_P : ∀ s ∈ aligned, ∀ t, ∀ x ∈
          (if _h : s.sub.treeSize < (Blossom.node weight head tail).treeSize then
            s.sub.reroot t else s.sub).allEdges, P x := fun s hs t x hx => by
        have hsz := hlt_al s hs
        rw [dite_eq_left hsz] at hx
        exact allEdges_reroot_symm s.sub t hsymm (hsub_P s hs) x hx
      rcases he with hsub | hring
      · simp only [List.flatMap_cons, List.flatMap_append, List.mem_append] at hsub
        rcases hsub with hpiv | hsuf | hpr
        · exact hrf_P pivot (hrot.subset List.mem_cons_self) w e hpiv
        · obtain ⟨s, hs, hse⟩ := List.mem_flatMap.mp hsuf
          exact hsub_P s (hrot.subset (List.mem_cons_of_mem _ (List.mem_append_left _ hs))) e hse
        · exact allEdges_rerootEvenPrefix_symm
            (fun s hs => hsub_P s (List.mem_of_mem_take hs))
            (fun s hs => hrf_P s (List.mem_of_mem_take hs)) e hpr
      · have hmap_e : ∀ rf, (rerootEvenPrefix rf (aligned.take j)).map (fun s => s.edge.toPair) =
            (aligned.take j).map (fun s => s.edge.toPair) := fun rf => by
          simpa only [List.map_map, Function.comp_def] using
            congrArg (List.map CycleEdge.toPair) (map_edge_rerootEvenPrefix rf (aligned.take j))
        rw [List.map_cons, List.map_append, hmap_e, ← List.map_append] at hring
        exact hal_edges e ((hrot.map _).subset (by simpa only [List.map_cons] using hring))
termination_by b => b.treeSize
decreasing_by exact hsz

/-- Rerooting moves the blossom's base to `w` (unconditionally, without requiring `StructValid`). -/
theorem base_reroot : ∀ {b : Blossom n} {w : Fin n}, w ∈ b.verts → (b.reroot w).base = w
  | .leaf v, w, hw => by
    rw [verts_leaf] at hw
    simp [reroot, base_leaf, Finset.mem_singleton.mp hw]
  | .node weight head tail, w, hw => by
    rw [reroot]
    dsimp only
    set ring := head :: tail
    set idx := ring.findIdx fun s => decide (w ∈ s.sub.verts)
    set aligned := if idx % 2 = 0 then ring else reverseRing ring
    obtain ⟨_, hlt_al⟩ := reroot_aligned_perm_and_lt weight head tail idx
    set j := if idx % 2 = 0 then idx
      else if idx < ring.length then ring.length - idx else ring.length
    have hi_lt : idx < ring.length := List.findIdx_lt_length_of_exists <| by
      obtain ⟨s, hs, hws⟩ := mem_verts_node_iff.mp hw
      exact ⟨s, hs, decide_eq_true hws⟩
    have hwi : w ∈ ring[idx].sub.verts := of_decide_eq_true (List.findIdx_getElem (w := hi_lt))
    have hj_lt : j < aligned.length := by
      dsimp only [aligned, j]
      split_ifs
      · exact hi_lt
      · rw [length_reverseRing]
        omega
    have hwal : w ∈ (aligned[j]'hj_lt).sub.verts := by
      dsimp only [aligned, j]
      split_ifs with h
      · exact hwi
      · rw [getElem_reverseRing]
        have hmod : (ring.length - (ring.length - idx)) % ring.length = idx := by
          rw [show ring.length - (ring.length - idx) = idx by omega, Nat.mod_eq_of_lt hi_lt]
        simpa only [hmod] using hwi
    obtain ⟨pivot, suff, hrest⟩ : ∃ pivot suff, aligned.drop j = pivot :: suff :=
      List.exists_cons_of_ne_nil fun hemp => by
        have hlen := congrArg List.length hemp
        simp at hlen
        omega
    have hpiv_eq : pivot = aligned[j]'hj_lt := by
      have h0 : (aligned.drop j)[0]'(by rw [hrest]; simp) = aligned[j]'hj_lt := by
        simp [List.getElem_drop]
      simpa only [hrest, List.getElem_cons_zero] using h0
    have hsz : pivot.sub.treeSize < (Blossom.node weight head tail).treeSize :=
      hlt_al pivot (hpiv_eq ▸ List.getElem_mem hj_lt)
    rw [hrest, base_node, dite_eq_left hsz]
    exact base_reroot (hpiv_eq ▸ hwal)
termination_by b => b.treeSize
decreasing_by exact hsz

/-! ### Structural validity under `reroot` -/

private theorem ringAligned_rotate_split {ring : List (BlossomSlot (Blossom n) n)}
    (halign : RingAligned ring) {j : ℕ} (hj : j < ring.length) :
    RingAligned (ring.drop j ++ ring.take j) := by
  have hrot : ring.drop j ++ ring.take j = ring.rotate j := by
    rw [List.rotate_eq_drop_append_take (Nat.le_of_lt hj)]
  rw [hrot]
  intro i hi
  simp only [List.length_rotate, List.getElem_rotate] at hi ⊢
  have hmod : ((i + 1) % ring.length + j) % ring.length =
      ((i + j) % ring.length + 1) % ring.length := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_mod ((i + j) % ring.length) 1,
      Nat.mod_mod, ← Nat.add_mod, show i + 1 + j = i + j + 1 by omega]
  simpa only [hmod] using halign ((i + j) % ring.length) (Nat.mod_lt _ (by omega))

private theorem oddSlotsMatched_drop_even {tail : List (BlossomSlot (Blossom n) n)}
    (hodd : OddSlotsMatched tail) {j : ℕ} (hj_even : j % 2 = 0) :
    OddSlotsMatched (tail.drop j) := by
  obtain ⟨⟨q, hq⟩, hall⟩ := oddSlotsMatched_iff_getElem.mp hodd
  rw [oddSlotsMatched_iff_getElem]
  refine ⟨⟨(tail.length - j) / 2, by rw [List.length_drop]; omega⟩, fun k hk => ?_⟩
  rw [List.length_drop] at hk
  simpa only [List.getElem_drop, show j + 2 * k = 2 * (j / 2 + k) by omega,
    show j + (2 * k + 1) = 2 * (j / 2 + k) + 1 by omega] using hall (j / 2 + k) (by omega)

private theorem rerootEvenPrefix_valid_matched {rf : Blossom n → Fin n → Blossom n} :
    ∀ {l : List (BlossomSlot (Blossom n) n)},
      Even l.length →
      (∀ (k : ℕ) (hk : 2 * k + 1 < l.length),
        l[2 * k].edge.exitVert ∈ l[2 * k].sub.verts ∧
        l[2 * k].edge.nextEntry ∈ l[2 * k + 1].sub.verts) →
      (∀ s ∈ l, ∀ t, rf s.sub t = s.sub.reroot t ∧ (s.sub.reroot t).StructValid) →
      (∀ s ∈ rerootEvenPrefix rf l, s.sub.StructValid) ∧
        OddSlotsMatched (rerootEvenPrefix rf l)
  | [], _, _, _ => ⟨(fun _ h => by cases h), trivial⟩
  | [_], hev, _, _ => by
    simp only [List.length_singleton] at hev
    exact absurd hev (by decide)
  | e₁ :: e₂ :: rest, hev, hpair, hrf => by
    obtain ⟨h1v, h2v⟩ := hpair 0 (by simp)
    obtain ⟨heq1, hv1⟩ := hrf e₁ List.mem_cons_self e₁.edge.exitVert
    obtain ⟨heq2, hv2⟩ := hrf e₂ (List.mem_cons_of_mem _ List.mem_cons_self) e₁.edge.nextEntry
    have ⟨hval, hodd⟩ := rerootEvenPrefix_valid_matched (l := rest)
      (by obtain ⟨q, hq⟩ := hev; exact ⟨q - 1, by simp at hq; omega⟩)
      (fun k hk => by
        simpa only [show 2 * (k + 1) = 2 * k + 2 by omega,
          show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, List.getElem_cons_succ] using
          hpair (k + 1) (by simp; omega))
      (fun s hs => hrf s (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs)))
    refine ⟨fun s hs => ?_,
      ⟨(heq1 ▸ base_reroot h1v).symm, (heq2 ▸ base_reroot h2v).symm, hodd⟩⟩
    rcases List.mem_cons.mp hs with rfl | hs
    · exact heq1 ▸ hv1
    · rcases List.mem_cons.mp hs with rfl | hs
      · exact heq2 ▸ hv2
      · exact hval s hs

/-- Rerooting preserves structural validity (unconditionally, even when `w ∉ b.verts`). -/
theorem structValid_reroot :
    ∀ {b : Blossom n}, b.StructValid → ∀ w : Fin n, (b.reroot w).StructValid
  | .leaf v, _, _ => by simpa only [reroot] using structValid_leaf v
  | .node weight head tail, hb, w => by
    obtain ⟨htail_ge, hsub_valid, hdisj, halign, hodd⟩ :=
      (structValid_node_iff weight head tail).mp hb
    rw [reroot]
    dsimp only
    set ring := head :: tail
    set idx := ring.findIdx fun s => decide (w ∈ s.sub.verts)
    set aligned := if idx % 2 = 0 then ring else reverseRing ring
    obtain ⟨hperm_al, hlt_al⟩ := reroot_aligned_perm_and_lt weight head tail idx
    set j := if idx % 2 = 0 then idx
      else if idx < ring.length then ring.length - idx else ring.length
    cases hrest : aligned.drop j with
    | nil => exact hb
    | cons pivot suff =>
      have hj_lt : j < aligned.length := Nat.lt_of_not_ge fun hge => by
        simp [List.drop_eq_nil_of_le hge] at hrest
      have hal : aligned.length = ring.length ∧ RingAligned aligned ∧
          OddSlotsMatched aligned.tail ∧ j % 2 = 0 := by
        obtain ⟨q, hq⟩ := hodd.even_length
        dsimp only [aligned, j] at hj_lt ⊢
        split_ifs at hj_lt ⊢ with h1 h2
        · exact ⟨rfl, halign, hodd, h1⟩
        · exact ⟨length_reverseRing ring, reverseRing_ringAligned halign,
            reverseRing_oddSlotsMatched hodd, by simp only [ring, List.length_cons, hq]; omega⟩
        · rw [length_reverseRing] at hj_lt
          omega
      obtain ⟨hlen_al, halign_al, hodd_al, hj_ev⟩ := hal
      have hsub_al : ∀ s ∈ aligned, s.sub.StructValid := fun s hs => by
        obtain ⟨t, ht, hts⟩ := List.mem_map.mp (hperm_al.subset (List.mem_map_of_mem hs))
        exact hts ▸ hsub_valid t ht
      have hrot_eq : pivot :: (suff ++ aligned.take j) = aligned.drop j ++ aligned.take j := by
        rw [hrest, List.cons_append]
      have hrot : (pivot :: (suff ++ aligned.take j)).Perm aligned :=
        hrot_eq ▸ List.perm_append_comm.trans (List.Perm.of_eq (List.take_append_drop j aligned))
      set rf : Blossom n → Fin n → Blossom n := fun sub target =>
        if _h : sub.treeSize < (Blossom.node weight head tail).treeSize then
          sub.reroot target else sub
      have hrf_v : ∀ s ∈ aligned, ∀ t,
          rf s.sub t = s.sub.reroot t ∧ (s.sub.reroot t).StructValid := fun s hs t =>
        ⟨dite_eq_left (hlt_al s hs), structValid_reroot (hsub_al s hs) t⟩
      set newRing : List (BlossomSlot (Blossom n) n) :=
        ⟨rf pivot.sub w, pivot.edge⟩ :: (suff ++ rerootEvenPrefix rf (aligned.take j))
      have hve_eq :
          (newRing.map fun s => (s.sub.verts, s.edge)) =
          (pivot :: (suff ++ aligned.take j)).map fun s => (s.sub.verts, s.edge) := by
        have hpref_ve := map_verts_edge_rerootEvenPrefix (rf := rf) (l := aligned.take j)
          fun s hs t => by rw [(hrf_v s (List.mem_of_mem_take hs) t).1, verts_reroot]
        simp only [newRing, List.map_cons, List.map_append,
          (hrf_v pivot (hrot.subset List.mem_cons_self) w).1, verts_reroot, hpref_ve]
      have ⟨hpref_val, hpref_odd⟩ := rerootEvenPrefix_valid_matched (l := aligned.take j)
        ⟨j / 2, by rw [List.length_take_of_le (Nat.le_of_lt hj_lt)]; omega⟩
        (fun k hk => by
          rw [List.length_take_of_le (Nat.le_of_lt hj_lt)] at hk
          have ha := halign_al (2 * k) (by omega)
          simp only [Nat.mod_eq_of_lt (by omega : 2 * k + 1 < aligned.length)] at ha
          simpa only [List.getElem_take] using ha)
        (fun s hs => hrf_v s (List.mem_of_mem_take hs))
      obtain ⟨hlen_map, hget_map⟩ := List.ext_getElem_iff.mp hve_eq
      simp only [List.length_map, List.getElem_map, Prod.mk.injEq] at hlen_map hget_map
      refine (structValid_node_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_, ?_⟩
      · have hrot_len := hrot.length_eq.trans hlen_al
        simp only [newRing, List.length_cons, ring] at hlen_map hrot_len
        omega
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | hs
        · obtain ⟨heq, hval⟩ := hrf_v pivot (hrot.subset List.mem_cons_self) w
          simpa only [rf, heq] using hval
        · rcases List.mem_append.mp hs with hs | hs
          · exact hsub_al s (hrot.subset (List.mem_cons_of_mem _ (List.mem_append_left _ hs)))
          · exact hpref_val s hs
      · have hpw_rot :
            ((pivot :: (suff ++ aligned.take j)).map fun s => (s.sub.verts, s.edge)).Pairwise
            fun a b => Disjoint a.1 b.1 := by
          have h1 : (ring.map BlossomSlot.sub).Pairwise fun b₁ b₂ => Disjoint b₁.verts b₂.verts :=
            (List.pairwise_map (f := BlossomSlot.sub)).mpr hdisj
          simpa only [List.pairwise_map] using
            h1.perm ((hrot.map _).trans hperm_al).symm (fun h => h.symm)
        rw [← hve_eq, List.pairwise_map] at hpw_rot
        exact hpw_rot
      · intro i hi
        have hi' : i < (pivot :: (suff ++ aligned.take j)).length := hlen_map ▸ hi
        obtain ⟨hv1, he1⟩ := hget_map i hi hi'
        have hmod : (i + 1) % newRing.length =
            (i + 1) % (pivot :: (suff ++ aligned.take j)).length := by rw [hlen_map]
        obtain ⟨hv2, _⟩ := hget_map ((i + 1) % newRing.length)
          (Nat.mod_lt _ (by omega)) (hmod ▸ Nat.mod_lt _ (by omega))
        change (newRing[i]'hi).edge.exitVert ∈ (newRing[i]'hi).sub.verts ∧
          (newRing[i]'hi).edge.nextEntry ∈
            (newRing[(i + 1) % newRing.length]'(Nat.mod_lt _ (by omega))).sub.verts
        rw [hv1, he1, hv2]
        simpa only [hmod] using (hrot_eq ▸ ringAligned_rotate_split halign_al hj_lt) i hi'
      · have hsuff_eq : suff = aligned.tail.drop j := by
          simpa only [hrest, List.tail_cons] using
            (List.tail_drop.trans List.drop_tail.symm : (aligned.drop j).tail = aligned.tail.drop j)
        exact OddSlotsMatched.append (hsuff_eq ▸ oddSlotsMatched_drop_even hodd_al hj_ev) hpref_odd
termination_by b => b.treeSize
decreasing_by exact hlt_al s hs

/-! ### Non-vacuity witness: rerooting a triangle blossom -/

private example :
    let b : Blossom 3 :=
      .node 2 ⟨.leaf 0, ⟨0, 1⟩⟩ [⟨.leaf 1, ⟨1, 2⟩⟩, ⟨.leaf 2, ⟨2, 0⟩⟩]
    b.StructValid ∧
    (b.reroot 1).base = 1 ∧
    (b.reroot 1).verts = {0, 1, 2} ∧
    (b.reroot 1).StructValid := by
  intro b
  have hb : b.StructValid := by
    rw [structValid_node_iff]
    refine ⟨by decide, ?_, ?_, ?_, ?_⟩
    · intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> exact structValid_leaf _
    · simp [verts_leaf]
    · intro i hi
      match i with
      | 0 => simp [verts_leaf]
      | 1 => simp [verts_leaf]
      | 2 => simp [verts_leaf]
    · exact ⟨by simp [base_leaf], by simp [base_leaf], trivial⟩
  have h1 : (1 : Fin 3) ∈ b.verts := by
    rw [mem_verts_node_iff]
    exact ⟨⟨.leaf 1, ⟨1, 2⟩⟩, by simp, by simp [verts_leaf]⟩
  have hv : b.verts = {0, 1, 2} := by
    rw [verts_node]
    simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, verts_leaf]
    decide
  exact ⟨hb, base_reroot h1, (verts_reroot b 1).trans hv, structValid_reroot hb 1⟩

end Blossom

end Cslib.Algorithms.Lean.Matching
