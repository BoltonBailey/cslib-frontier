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
* `Cslib.Algorithms.Lean.Matching.Blossom.StructValid`: structural well-formedness of a blossom.
* `Cslib.Algorithms.Lean.Matching.Blossom.reroot`: base-shifting (path lifting) through nested
  blossoms.

## Main results

* `Blossom.base_mem_verts`: `b.base ∈ b.verts`.
* `Blossom.endpoints_internalMatching_perm`:
  `(b.base :: endpoints b.internalMatching).Perm b.verts.toList`.
* `Blossom.odd_card_verts`, `Blossom.three_le_card_verts`: odd cardinality and size `≥ 3` for
  non-trivial blossoms.
* `Blossom.countP_crossesCut_eq_one_of_extends`: every nested odd cut in `b` is crossed once by
  any perfect matching extending `b.internalMatching`.
* `Blossom.verts_reroot`, `Blossom.base_reroot`, `Blossom.structValid_reroot`,
  `Blossom.oddSetEntries_reroot_perm`, `Blossom.allEdges_reroot_symm`: invariance under `reroot`.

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

private theorem perm_foldr_union_toList {l : List (Finset (Fin n))}
    (hdisj : l.Pairwise Disjoint) :
    (l.flatMap Finset.toList).Perm (l.foldr (· ∪ ·) (∅ : Finset (Fin n))).toList := by
  induction l with
  | nil => simp
  | cons s l ih =>
    rw [List.pairwise_cons] at hdisj
    rw [List.flatMap_cons, List.foldr_cons]
    refine ((ih hdisj.2).append_left _).trans ?_
    have hd := Cslib.ForMathlib.Finset.disjoint_foldr_union hdisj.1
    rw [List.perm_ext_iff_of_nodup
      (List.nodup_append.mpr ⟨Finset.nodup_toList _, Finset.nodup_toList _,
        fun _ hx1 _ hx2 heq => Finset.disjoint_left.mp hd (Finset.mem_toList.mp hx1)
          (heq ▸ Finset.mem_toList.mp hx2)⟩)
      (Finset.nodup_toList _)]
    simp

private theorem perm_bases_append_flatMap {l : List (BlossomSlot (Blossom n) n)}
    (hval : ∀ s ∈ l, (s.sub.base :: endpoints s.sub.internalMatching).Perm s.sub.verts.toList) :
    ((l.map fun s => s.sub.base) ++ endpoints (l.flatMap fun s => s.sub.internalMatching)).Perm
      (l.flatMap fun s => s.sub.verts.toList) := by
  induction l with
  | nil => simp [endpoints]
  | cons s l ih =>
    rw [List.map_cons, List.flatMap_cons, endpoints_append, List.flatMap_cons]
    have hs := hval s List.mem_cons_self
    have hl := ih fun t ht => hval t (List.mem_cons_of_mem _ ht)
    have hswap : ((s.sub.base :: l.map fun t => t.sub.base) ++
        (endpoints s.sub.internalMatching ++
          endpoints (l.flatMap fun t => t.sub.internalMatching))).Perm
        ((s.sub.base :: endpoints s.sub.internalMatching) ++
          ((l.map fun t => t.sub.base) ++
            endpoints (l.flatMap fun t => t.sub.internalMatching))) := by
      simp only [List.cons_append]
      refine List.Perm.cons _ ?_
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.perm_append_comm.append_right _
    exact hswap.trans (hs.append hl)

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
    exact (h1.trans (perm_bases_append_flatMap hrec)).trans
      (hflat_eq ▸ perm_foldr_union_toList (List.pairwise_map.mpr hdisj))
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

private theorem length_reverseRing (ring : List (BlossomSlot (Blossom n) n)) :
    (reverseRing ring).length = ring.length := by
  unfold reverseRing
  split_ifs with h
  · simp [h]
  · simp

private theorem getElem_reverseRing {ring : List (BlossomSlot (Blossom n) n)} (i : ℕ)
    (hi : i < (reverseRing ring).length) :
    (reverseRing ring)[i] =
      let L := ring.length
      let orig := ring[(L - i) % L]'(Nat.mod_lt _ (by rw [length_reverseRing] at hi; omega))
      let prev := ring[(L - i - 1) % L]'(Nat.mod_lt _ (by rw [length_reverseRing] at hi; omega))
      ⟨orig.sub, ⟨prev.edge.nextEntry, prev.edge.exitVert⟩⟩ := by
  have hne : ring.length ≠ 0 := by rw [length_reverseRing] at hi; omega
  simp [reverseRing, hne]

private theorem map_sub_reverseRing_perm (ring : List (BlossomSlot (Blossom n) n)) :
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

private theorem reverseRing_ringAligned {ring : List (BlossomSlot (Blossom n) n)}
    (h : RingAligned ring) : RingAligned (reverseRing ring) := by
  intro i hi
  have hlen : (reverseRing ring).length = ring.length := length_reverseRing ring
  have hi' : i < ring.length := hlen ▸ hi
  have hpos : 0 < ring.length := by omega
  set L := ring.length
  rw [getElem_reverseRing i hi, getElem_reverseRing ((i + 1) % (reverseRing ring).length)
    (Nat.mod_lt _ (by omega))]
  have hprev : (L - i - 1) % L < L := Nat.mod_lt _ hpos
  have halign := h ((L - i - 1) % L) hprev
  have hmod1 : ((ring.length - i - 1) % ring.length + 1) % ring.length =
      (ring.length - i) % ring.length := by
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · rw [Nat.mod_eq_of_lt (by omega : ring.length - 0 - 1 < ring.length),
        show ring.length - 0 - 1 + 1 = ring.length by omega, Nat.mod_self, Nat.sub_zero,
        Nat.mod_self]
    · rw [Nat.mod_eq_of_lt (by omega : ring.length - i - 1 < ring.length),
        show ring.length - i - 1 + 1 = ring.length - i by omega]
  have hmod2 : (ring.length - (i + 1) % ring.length) % ring.length =
      (ring.length - i - 1) % ring.length := by
    by_cases hlast : i + 1 = ring.length
    · rw [hlast, Nat.mod_self, Nat.sub_zero, Nat.mod_self,
        show ring.length - i - 1 = 0 by omega, Nat.zero_mod]
    · rw [Nat.mod_eq_of_lt (by omega : i + 1 < ring.length),
        show ring.length - (i + 1) = ring.length - i - 1 by omega]
  exact ⟨by simpa only [L, hmod1] using halign.2,
    by simpa only [L, hlen, hmod2] using halign.1⟩

private theorem oddSlotsMatched_iff_getElem {l : List (BlossomSlot (Blossom n) n)} :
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
cycle and recursing into the affected sub-blossoms. -/
@[expose] def reroot : Blossom n → Fin n → Blossom n
  | .leaf v, _ => .leaf v
  | .node weight head tail, w =>
      let ring := head :: tail
      let idx := ring.findIdx fun s => decide (w ∈ s.sub.verts)
      let aligned := if idx % 2 = 0 then ring else reverseRing ring
      let j := aligned.findIdx fun s => decide (w ∈ s.sub.verts)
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

/-! ### Helper lemmas for `reroot` invariance -/

private theorem pairwise_disjoint_of_map_sub_perm {l₁ l₂ : List (BlossomSlot (Blossom n) n)}
    (h : (l₁.map BlossomSlot.sub).Perm (l₂.map BlossomSlot.sub))
    (hd : l₂.Pairwise fun s₁ s₂ => Disjoint s₁.sub.verts s₂.sub.verts) :
    l₁.Pairwise fun s₁ s₂ => Disjoint s₁.sub.verts s₂.sub.verts := by
  have h2 : (l₂.map BlossomSlot.sub).Pairwise fun b₁ b₂ => Disjoint b₁.verts b₂.verts :=
    (List.pairwise_map (f := BlossomSlot.sub)).mpr hd
  exact (List.pairwise_map (f := BlossomSlot.sub)).mp
    (h2.perm h.symm (by intro _ _ hab; exact hab.symm))

private theorem findIdx_reverseRing_even {ring : List (BlossomSlot (Blossom n) n)}
    (hodd : Odd ring.length)
    (hdisj : ring.Pairwise fun s₁ s₂ => Disjoint s₁.sub.verts s₂.sub.verts)
    {w : Fin n} (hw : ∃ s ∈ ring, w ∈ s.sub.verts)
    (hidx_odd : (ring.findIdx fun s => decide (w ∈ s.sub.verts)) % 2 ≠ 0) :
    ((reverseRing ring).findIdx fun s => decide (w ∈ s.sub.verts)) % 2 = 0 := by
  set L := ring.length
  have hpos : 0 < L := by obtain ⟨k, hk⟩ := hodd; omega
  set i := ring.findIdx fun s => decide (w ∈ s.sub.verts)
  have hi_lt : i < L := List.findIdx_lt_length_of_exists <| by
    obtain ⟨s, hs, hws⟩ := hw; exact ⟨s, hs, decide_eq_true hws⟩
  have hwi : w ∈ ring[i].sub.verts := of_decide_eq_true (List.findIdx_getElem (w := hi_lt))
  set j := L - i
  have hj_lt : j < (reverseRing ring).length := by rw [length_reverseRing]; omega
  have hwj : w ∈ (reverseRing ring)[j].sub.verts := by
    rw [getElem_reverseRing j hj_lt]
    have hmod : (ring.length - j) % ring.length = i := by
      rw [show ring.length - j = i by omega, Nat.mod_eq_of_lt hi_lt]
    simpa only [hmod] using hwi
  have hrev_disj := pairwise_disjoint_of_map_sub_perm (map_sub_reverseRing_perm ring) hdisj
  set k := (reverseRing ring).findIdx fun s => decide (w ∈ s.sub.verts)
  have hk_lt : k < (reverseRing ring).length := List.findIdx_lt_length_of_exists
    ⟨(reverseRing ring)[j], List.getElem_mem hj_lt, decide_eq_true hwj⟩
  have hwk : w ∈ (reverseRing ring)[k].sub.verts :=
    of_decide_eq_true (List.findIdx_getElem (w := hk_lt))
  have hkj : k = j := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Finset.disjoint_left.mp
        ((List.pairwise_iff_getElem.mp hrev_disj) k j hk_lt hj_lt hlt) hwk hwj
    · exact Finset.disjoint_left.mp
        ((List.pairwise_iff_getElem.mp hrev_disj) j k hj_lt hk_lt hgt) hwj hwk
  obtain ⟨q, hq⟩ := hodd
  omega

private theorem rerootEvenPrefix_length (rf : Blossom n → Fin n → Blossom n)
    (l : List (BlossomSlot (Blossom n) n)) :
    (rerootEvenPrefix rf l).length = l.length := by
  fun_induction rerootEvenPrefix rf l with
  | case1 _ _ _ ih => simp [ih]
  | case2 => rfl

private def PairTargetsInVerts : List (BlossomSlot (Blossom n) n) → Prop
  | [] => True
  | [_] => False
  | e₁ :: e₂ :: rest =>
      e₁.edge.exitVert ∈ e₁.sub.verts ∧ e₁.edge.nextEntry ∈ e₂.sub.verts ∧ PairTargetsInVerts rest

private theorem pairTargetsInVerts_iff_getElem {l : List (BlossomSlot (Blossom n) n)} :
    PairTargetsInVerts l ↔
      Even l.length ∧
      ∀ (k : ℕ) (hk : 2 * k + 1 < l.length),
        l[2 * k].edge.exitVert ∈ l[2 * k].sub.verts ∧
        l[2 * k].edge.nextEntry ∈ l[2 * k + 1].sub.verts := by
  fun_induction PairTargetsInVerts l with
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

private theorem pairTargetsInVerts_take {ring : List (BlossomSlot (Blossom n) n)}
    (halign : RingAligned ring) {j : ℕ} (hj_lt : j < ring.length) (hj_even : j % 2 = 0) :
    PairTargetsInVerts (ring.take j) := by
  rw [pairTargetsInVerts_iff_getElem]
  have hlen : (ring.take j).length = j := List.length_take_of_le (Nat.le_of_lt hj_lt)
  refine ⟨⟨j / 2, by omega⟩, fun k hk => ?_⟩
  rw [hlen] at hk
  have ha := halign (2 * k) (by omega)
  simp only [Nat.mod_eq_of_lt (by omega : 2 * k + 1 < ring.length)] at ha
  simpa only [List.getElem_take] using ha

private theorem oddSlotsMatched_drop_even {head : BlossomSlot (Blossom n) n}
    {tail : List (BlossomSlot (Blossom n) n)} (hodd : OddSlotsMatched tail)
    {j : ℕ} (hj_even : j % 2 = 0) :
    OddSlotsMatched ((head :: tail).drop (j + 1)) := by
  change OddSlotsMatched (tail.drop j)
  obtain ⟨⟨q, hq⟩, hall⟩ := oddSlotsMatched_iff_getElem.mp hodd
  rw [oddSlotsMatched_iff_getElem]
  refine ⟨⟨(tail.length - j) / 2, by rw [List.length_drop]; omega⟩, fun k hk => ?_⟩
  rw [List.length_drop] at hk
  have hpair := hall (j / 2 + k) (by omega)
  simpa only [List.getElem_drop, show j + 2 * k = 2 * (j / 2 + k) by omega,
    show j + (2 * k + 1) = 2 * (j / 2 + k) + 1 by omega] using hpair

private theorem ringAligned_rotate_split {ring : List (BlossomSlot (Blossom n) n)}
    (halign : RingAligned ring) {j : ℕ} (hj : j < ring.length) :
    RingAligned (ring.drop j ++ ring.take j) := by
  intro i hi
  set L := ring.length
  have hlen : (ring.drop j ++ ring.take j).length = L := by
    rw [List.length_append, List.length_drop, List.length_take_of_le (Nat.le_of_lt hj)]; omega
  have hget : ∀ (m : ℕ) (hm : m < (ring.drop j ++ ring.take j).length),
      (ring.drop j ++ ring.take j)[m]'hm = ring[(j + m) % L]'(Nat.mod_lt _ (by omega)) := by
    intro m hm
    have hdrop_len : (ring.drop j).length = L - j := List.length_drop
    by_cases hlt : m < L - j
    · rw [List.getElem_append_left (by omega), List.getElem_drop]
      congr 1; rw [Nat.mod_eq_of_lt (by omega)]
    · rw [List.getElem_append_right (by omega), List.getElem_take]
      congr 1
      have hmL : m < L := hlen ▸ hm
      have hmod : (j + m) % L = m - (L - j) := by
        rw [show j + m = L + (m - (L - j)) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)]
      rw [hmod, hdrop_len]
  rw [hget i hi, hget ((i + 1) % (ring.drop j ++ ring.take j).length) (Nat.mod_lt _ (by omega))]
  have ha := halign ((j + i) % L) (Nat.mod_lt _ (by omega))
  have hmod_next : (j + (i + 1) % (ring.drop j ++ ring.take j).length) % L =
      ((j + i) % L + 1) % L := by
    rw [hlen, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_mod ((j + i) % L) 1,
      Nat.mod_mod, ← Nat.add_mod, show j + (i + 1) = j + i + 1 by omega]
  simpa only [hmod_next] using ha

private theorem ringAligned_of_same_verts_edges {l₁ l₂ : List (BlossomSlot (Blossom n) n)}
    (halign : RingAligned l₁) (hlen : l₁.length = l₂.length)
    (hsame : ∀ (i : ℕ) (hi : i < l₁.length),
      (l₂[i]'(hlen ▸ hi)).sub.verts = l₁[i].sub.verts ∧
      (l₂[i]'(hlen ▸ hi)).edge = l₁[i].edge) :
    RingAligned l₂ := by
  intro i hi
  have hi₁ : i < l₁.length := hlen ▸ hi
  have hnext₁ : (i + 1) % l₁.length < l₁.length := Nat.mod_lt _ (by omega)
  have h1 := hsame i hi₁
  have h2 := hsame ((i + 1) % l₁.length) hnext₁
  have ha := halign i hi₁
  refine ⟨?_, ?_⟩
  · rw [h1.1, h1.2]; exact ha.1
  · have hmod_eq : (i + 1) % l₂.length = (i + 1) % l₁.length := by rw [hlen]
    have hsub : (l₂[(i + 1) % l₂.length]'(Nat.mod_lt _ (by omega))).sub.verts =
        (l₁[(i + 1) % l₁.length]'hnext₁).sub.verts := by simpa only [hmod_eq] using h2.1
    rw [h1.2, hsub]; exact ha.2

private theorem rerootEvenPrefix_props {rf : Blossom n → Fin n → Blossom n}
    {l : List (BlossomSlot (Blossom n) n)} (htarg : PairTargetsInVerts l)
    (hrf : ∀ s ∈ l, ∀ target ∈ s.sub.verts,
      (rf s.sub target).verts = s.sub.verts ∧
      (rf s.sub target).base = target ∧
      (rf s.sub target).StructValid ∧
      (rf s.sub target).oddSetEntries.Perm s.sub.oddSetEntries ∧
      ∀ x ∈ (rf s.sub target).allEdges, x ∈ s.sub.allEdges ∨ (x.2, x.1) ∈ s.sub.allEdges) :
    (∀ (k : ℕ) (hk : k < l.length),
      ((rerootEvenPrefix rf l)[k]'(by rw [rerootEvenPrefix_length]; exact hk)).sub.verts =
        l[k].sub.verts ∧
      ((rerootEvenPrefix rf l)[k]'(by rw [rerootEvenPrefix_length]; exact hk)).edge = l[k].edge) ∧
    (∀ s ∈ rerootEvenPrefix rf l, s.sub.StructValid) ∧
    OddSlotsMatched (rerootEvenPrefix rf l) ∧
    ((rerootEvenPrefix rf l).flatMap fun s => s.sub.oddSetEntries).Perm
      (l.flatMap fun s => s.sub.oddSetEntries) ∧
    (∀ x ∈ (rerootEvenPrefix rf l).flatMap (fun s => s.sub.allEdges),
      x ∈ l.flatMap (fun s => s.sub.allEdges) ∨
        (x.2, x.1) ∈ l.flatMap (fun s => s.sub.allEdges)) ∧
    (rerootEvenPrefix rf l).map (fun s => s.edge.toPair) = l.map (fun s => s.edge.toPair) := by
  fun_induction rerootEvenPrefix rf l with
  | case1 e₁ e₂ rest ih =>
    obtain ⟨h1v, h2v, hrest⟩ := htarg
    have hp1 := hrf e₁ List.mem_cons_self e₁.edge.exitVert h1v
    have hp2 := hrf e₂ (List.mem_cons_of_mem _ List.mem_cons_self) e₁.edge.nextEntry h2v
    obtain ⟨hget, hval, hodd, hperm, hedges, hmap⟩ :=
      ih hrest fun s hs => hrf s (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs))
    refine ⟨?_, ?_, ⟨hp1.2.1.symm, hp2.2.1.symm, hodd⟩, ?_, ?_,
      by simp only [rerootEvenPrefix, List.map_cons, hmap]⟩
    · intro k hk
      cases k with
      | zero => exact ⟨hp1.1, rfl⟩
      | succ k =>
        cases k with
        | zero => exact ⟨hp2.1, rfl⟩
        | succ k =>
          simpa only [rerootEvenPrefix, List.getElem_cons_succ] using hget k (by simp at hk; omega)
    · intro s hs
      simp only [rerootEvenPrefix, List.mem_cons] at hs
      rcases hs with rfl | rfl | hs
      · exact hp1.2.2.1
      · exact hp2.2.2.1
      · exact hval s hs
    · simp only [rerootEvenPrefix, List.flatMap_cons]
      exact hp1.2.2.2.1.append (hp2.2.2.2.1.append hperm)
    · intro x hx
      simp only [rerootEvenPrefix, List.flatMap_cons, List.mem_append] at hx ⊢
      rcases hx with hx | hx | hx
      · exact (hp1.2.2.2.2 x hx).imp Or.inl Or.inl
      · exact (hp2.2.2.2.2 x hx).imp (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inl)
      · exact (hedges x hx).imp (Or.inr ∘ Or.inr) (Or.inr ∘ Or.inr)
  | case2 rest hmatch =>
    cases rest with
    | nil => simp [rerootEvenPrefix, OddSlotsMatched]
    | cons e r =>
      cases r with
      | nil => exact False.elim htarg
      | cons e₂ r₂ => exact False.elim (hmatch e e₂ r₂ rfl)

private theorem pairwise_disjoint_of_same_verts {l₁ l₂ : List (BlossomSlot (Blossom n) n)}
    (hdisj : l₁.Pairwise fun s₁ s₂ => Disjoint s₁.sub.verts s₂.sub.verts)
    (hlen : l₁.length = l₂.length)
    (hverts : ∀ (i : ℕ) (hi : i < l₁.length),
      (l₂[i]'(hlen ▸ hi)).sub.verts = l₁[i].sub.verts) :
    l₂.Pairwise fun s₁ s₂ => Disjoint s₁.sub.verts s₂.sub.verts := by
  rw [List.pairwise_iff_getElem] at hdisj ⊢
  intro i j hi hj hij
  rw [hverts i (hlen ▸ hi), hverts j (hlen ▸ hj)]
  exact hdisj i j (hlen ▸ hi) (hlen ▸ hj) hij

private theorem map_verts_eq_of_same {l₁ l₂ : List (BlossomSlot (Blossom n) n)}
    (hlen : l₁.length = l₂.length)
    (hverts : ∀ (i : ℕ) (hi : i < l₁.length),
      (l₂[i]'(hlen ▸ hi)).sub.verts = l₁[i].sub.verts) :
    (l₂.map fun s => s.sub.verts) = (l₁.map fun s => s.sub.verts) := by
  rw [List.ext_getElem_iff]
  refine ⟨by simp [hlen], fun i h1 h2 => ?_⟩
  simp only [List.getElem_map]
  exact hverts i (by simpa using h2)

/-- Bundle of structural invariants preserved on a rotated/rerooted cycle. -/
private theorem reroot_node_combine {weight : ℕ} {head : BlossomSlot (Blossom n) n}
    {tail : List (BlossomSlot (Blossom n) n)}
    {aligned : List (BlossomSlot (Blossom n) n)}
    (haligned_perm : (aligned.map BlossomSlot.sub).Perm ((head :: tail).map BlossomSlot.sub))
    (haligned_len : aligned.length = (head :: tail).length)
    (haligned_sub : ∀ s ∈ aligned, s.sub.StructValid)
    (haligned_disj : aligned.Pairwise fun s₁ s₂ => Disjoint s₁.sub.verts s₂.sub.verts)
    (haligned_align : RingAligned aligned)
    (haligned_odd : OddSlotsMatched aligned.tail)
    (haligned_edges : ∀ x ∈ aligned.map (fun s => s.edge.toPair),
      x ∈ (head :: tail).map (fun s => s.edge.toPair) ∨
        (x.2, x.1) ∈ (head :: tail).map (fun s => s.edge.toPair))
    {j : ℕ} (hj_lt : j < aligned.length) (hj_even : j % 2 = 0)
    {pivot : BlossomSlot (Blossom n) n} {suff : List (BlossomSlot (Blossom n) n)}
    (hrest_eq : aligned.drop j = pivot :: suff)
    {w : Fin n} (hwpivot : w ∈ pivot.sub.verts)
    {rf : Blossom n → Fin n → Blossom n}
    (hrf : ∀ s ∈ aligned, ∀ target ∈ s.sub.verts,
      (rf s.sub target).verts = s.sub.verts ∧
      (rf s.sub target).base = target ∧
      (rf s.sub target).StructValid ∧
      (rf s.sub target).oddSetEntries.Perm s.sub.oddSetEntries ∧
      ∀ x ∈ (rf s.sub target).allEdges, x ∈ s.sub.allEdges ∨ (x.2, x.1) ∈ s.sub.allEdges)
    (htail_ge : 2 ≤ tail.length) :
    let pref := aligned.take j
    let b' : Blossom n :=
      .node weight ⟨rf pivot.sub w, pivot.edge⟩ (suff ++ rerootEvenPrefix rf pref)
    b'.verts = (Blossom.node weight head tail).verts ∧
    b'.base = w ∧
    b'.StructValid ∧
    b'.oddSetEntries.Perm (Blossom.node weight head tail).oddSetEntries ∧
    ∀ x ∈ b'.allEdges,
      x ∈ (Blossom.node weight head tail).allEdges ∨
        (x.2, x.1) ∈ (Blossom.node weight head tail).allEdges := by
  intro pref b'
  set newHead : BlossomSlot (Blossom n) n := ⟨rf pivot.sub w, pivot.edge⟩
  set newTail : List (BlossomSlot (Blossom n) n) := suff ++ rerootEvenPrefix rf pref
  have hrot_eq : pivot :: (suff ++ pref) = aligned.drop j ++ aligned.take j := by
    rw [hrest_eq, List.cons_append]
  have hrot_perm : (pivot :: (suff ++ pref)).Perm aligned :=
    hrot_eq ▸ List.perm_append_comm.trans (List.Perm.of_eq (List.take_append_drop j aligned))
  have hpivot_mem : pivot ∈ aligned := hrot_perm.subset List.mem_cons_self
  have hpivot_spec := hrf pivot hpivot_mem w hwpivot
  obtain ⟨hpref_get, hpref_val, hpref_odd, hpref_perm, hpref_edges, hpref_map⟩ :=
    rerootEvenPrefix_props (pairTargetsInVerts_take haligned_align hj_lt hj_even)
      fun s hs => hrf s (List.mem_of_mem_take hs)
  have hlen_rot : (pivot :: (suff ++ pref)).length = (newHead :: newTail).length := by
    simp only [newTail, List.length_cons, List.length_append, rerootEvenPrefix_length]
  have hsame_ve : ∀ (i : ℕ) (hi : i < (pivot :: (suff ++ pref)).length),
      ((newHead :: newTail)[i]'(hlen_rot ▸ hi)).sub.verts =
        (pivot :: (suff ++ pref))[i].sub.verts ∧
      ((newHead :: newTail)[i]'(hlen_rot ▸ hi)).edge = (pivot :: (suff ++ pref))[i].edge := by
    intro i hi
    cases i with
    | zero => exact ⟨hpivot_spec.1, rfl⟩
    | succ i =>
      simp only [List.getElem_cons_succ, newTail]
      by_cases hsi : i < suff.length
      · rw [List.getElem_append_left hsi, List.getElem_append_left hsi]
        exact ⟨rfl, rfl⟩
      · have hpi : i - suff.length < pref.length := by
          simp only [List.length_cons, List.length_append] at hi
          omega
        rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        exact hpref_get (i - suff.length) hpi
  have hsub_perm : ((pivot :: (suff ++ pref)).map BlossomSlot.sub).Perm
      ((head :: tail).map BlossomSlot.sub) := (hrot_perm.map _).trans haligned_perm
  have hverts_eq : b'.verts = (Blossom.node weight head tail).verts := by
    rw [verts_node, verts_node, map_verts_eq_of_same hlen_rot (fun i hi => (hsame_ve i hi).1)]
    have hvp : ((pivot :: (suff ++ pref)).map fun s => s.sub.verts).Perm
        ((head :: tail).map fun s => s.sub.verts) := by
      simpa only [List.map_map, Function.comp_def] using hsub_perm.map verts
    ext v
    simp only [mem_foldr_union_iff]
    exact ⟨fun ⟨s, hs, hv⟩ => ⟨s, hvp.subset hs, hv⟩,
      fun ⟨s, hs, hv⟩ => ⟨s, hvp.symm.subset hs, hv⟩⟩
  have hnew_odd : OddSlotsMatched newTail := by
    have hsuff_eq : suff = aligned.drop (j + 1) := by
      have h1 : (aligned.drop j).tail = aligned.drop (j + 1) := by simp [List.tail_drop]
      rw [← h1, hrest_eq]
      rfl
    refine OddSlotsMatched.append (hsuff_eq ▸ ?_) hpref_odd
    cases aligned with
    | nil => simp at hj_lt
    | cons _ _ => exact oddSlotsMatched_drop_even haligned_odd hj_even
  have hnew_valid : b'.StructValid := by
    rw [structValid_node_iff]
    refine ⟨by have h := hlen_rot.symm.trans (hrot_perm.length_eq.trans haligned_len)
               simp only [List.length_cons] at h
               change 2 ≤ newTail.length
               omega,
      fun s hs => by
        rcases List.mem_cons.mp hs with rfl | hs
        · exact hpivot_spec.2.2.1
        · rcases List.mem_append.mp hs with hs | hp
          · exact haligned_sub s
              (hrot_perm.subset (List.mem_cons_of_mem _ (List.mem_append_left _ hs)))
          · exact hpref_val s hp,
      pairwise_disjoint_of_same_verts
        (pairwise_disjoint_of_map_sub_perm (hrot_perm.map _) haligned_disj)
        hlen_rot (fun i hi => (hsame_ve i hi).1),
      ringAligned_of_same_verts_edges
        (hrot_eq ▸ ringAligned_rotate_split haligned_align hj_lt) hlen_rot hsame_ve, hnew_odd⟩
  have hoddSets : b'.oddSetEntries.Perm (Blossom.node weight head tail).oddSetEntries := by
    rw [oddSetEntries_node, oddSetEntries_node, hverts_eq]
    refine List.Perm.cons _ (List.Perm.trans ?_
      (by simpa only [List.flatMap_map, Function.comp_def] using
        hsub_perm.flatMap_right oddSetEntries))
    simp only [List.flatMap_cons, List.flatMap_append]
    exact hpivot_spec.2.2.2.1.append (hpref_perm.append_left _)
  have hallEdges : ∀ x ∈ b'.allEdges,
      x ∈ (Blossom.node weight head tail).allEdges ∨
        (x.2, x.1) ∈ (Blossom.node weight head tail).allEdges := by
    intro x hx
    rw [allEdges_node, List.mem_append] at hx
    rw [allEdges_node, List.mem_append, List.mem_append]
    have hlift : ∀ y ∈ aligned.flatMap (fun s => s.sub.allEdges),
        y ∈ (head :: tail).flatMap (fun s => s.sub.allEdges) := fun y hy => by
      obtain ⟨s, hs, hys⟩ := List.mem_flatMap.mp hy
      obtain ⟨t, ht, hts⟩ := List.mem_map.mp (haligned_perm.subset (List.mem_map_of_mem hs))
      exact List.mem_flatMap.mpr ⟨t, ht, hts ▸ hys⟩
    rcases hx with hx | hx
    · simp only [List.flatMap_cons, List.flatMap_append, List.mem_append] at hx
      have hfm : ∀ y ∈ pref.flatMap (fun s => s.sub.allEdges),
          y ∈ (head :: tail).flatMap (fun s => s.sub.allEdges) := fun y hy => by
        obtain ⟨s, hs, hys⟩ := List.mem_flatMap.mp hy
        exact hlift y (List.mem_flatMap.mpr ⟨s, List.mem_of_mem_take hs, hys⟩)
      rcases hx with hx | hx | hx
      · exact (hpivot_spec.2.2.2.2 x hx).imp
          (fun h => Or.inl (hlift _ (List.mem_flatMap.mpr ⟨pivot, hpivot_mem, h⟩)))
          (fun h => Or.inl (hlift _ (List.mem_flatMap.mpr ⟨pivot, hpivot_mem, h⟩)))
      · obtain ⟨s, hs, hxs⟩ := List.mem_flatMap.mp hx
        exact Or.inl (Or.inl (hlift _ (List.mem_flatMap.mpr
          ⟨s, hrot_perm.subset (List.mem_cons_of_mem _ (List.mem_append_left _ hs)), hxs⟩)))
      · exact (hpref_edges x hx).imp (fun h => Or.inl (hfm _ h)) (fun h => Or.inl (hfm _ h))
    · have hx_rot : x ∈ (pivot :: (suff ++ pref)).map fun s => s.edge.toPair := by
        simp only [List.map_cons, List.map_append] at hx ⊢
        rwa [hpref_map] at hx
      exact (haligned_edges x ((hrot_perm.map _).subset hx_rot)).imp Or.inr Or.inr
  exact ⟨hverts_eq, by rw [base_node]; exact hpivot_spec.2.1, hnew_valid, hoddSets, hallEdges⟩

/-- Simultaneous structural specification of `Blossom.reroot`. -/
private theorem reroot_spec :
    ∀ {b : Blossom n}, b.StructValid → ∀ {w : Fin n}, w ∈ b.verts →
      (b.reroot w).verts = b.verts ∧
      (b.reroot w).base = w ∧
      (b.reroot w).StructValid ∧
      (b.reroot w).oddSetEntries.Perm b.oddSetEntries ∧
      ∀ x ∈ (b.reroot w).allEdges, x ∈ b.allEdges ∨ (x.2, x.1) ∈ b.allEdges
  | .leaf v, _, w, hw => by
    rw [verts_leaf] at hw
    obtain rfl : w = v := Finset.mem_singleton.mp hw
    simp only [reroot, base_leaf, true_and]
    exact ⟨structValid_leaf _, .refl _, fun _ hx => Or.inl hx⟩
  | .node weight head tail, hb, w, hw => by
    obtain ⟨htail_ge, hsub_valid, hdisj, halign, hodd⟩ :=
      (structValid_node_iff weight head tail).mp hb
    set ring := head :: tail
    set idx := ring.findIdx fun s => decide (w ∈ s.sub.verts)
    set aligned := if idx % 2 = 0 then ring else reverseRing ring
    have hring_odd : Odd ring.length := by
      obtain ⟨q, hq⟩ := hodd.even_length
      exact ⟨q, by simp only [ring, List.length_cons, hq]; omega⟩
    have hw_ring : ∃ s ∈ ring, w ∈ s.sub.verts := mem_verts_node_iff.mp hw
    have haligned :
        (aligned.map BlossomSlot.sub).Perm (ring.map BlossomSlot.sub) ∧
        aligned.length = ring.length ∧
        RingAligned aligned ∧
        OddSlotsMatched aligned.tail ∧
        (∀ x ∈ aligned.map (fun s => s.edge.toPair),
          x ∈ ring.map (fun s => s.edge.toPair) ∨
            (x.2, x.1) ∈ ring.map (fun s => s.edge.toPair)) ∧
        (aligned.findIdx fun s => decide (w ∈ s.sub.verts)) % 2 = 0 := by
      dsimp only [aligned]
      split_ifs with h
      · exact ⟨.refl _, rfl, halign, hodd, fun _ hx => Or.inl hx, h⟩
      · exact ⟨map_sub_reverseRing_perm ring, length_reverseRing ring,
          reverseRing_ringAligned halign, reverseRing_oddSlotsMatched hodd,
          fun _ hx => Or.inr (mem_map_edge_reverseRing hx),
          findIdx_reverseRing_even hring_odd hdisj hw_ring h⟩
    obtain ⟨haligned_perm, haligned_len, haligned_align, haligned_odd, haligned_edges, hj_even⟩ :=
      haligned
    have haligned_sub : ∀ s ∈ aligned, s.sub.StructValid := fun s hs => by
      obtain ⟨t, ht, hts⟩ := List.mem_map.mp (haligned_perm.subset (List.mem_map_of_mem hs))
      exact hts ▸ hsub_valid t ht
    set j := aligned.findIdx fun s => decide (w ∈ s.sub.verts)
    have hj_lt : j < aligned.length := List.findIdx_lt_length_of_exists <| by
      obtain ⟨s, hs, hws⟩ := hw_ring
      obtain ⟨t, ht, hts⟩ := List.mem_map.mp (haligned_perm.symm.subset (List.mem_map_of_mem hs))
      exact ⟨t, ht, decide_eq_true (hts ▸ hws)⟩
    obtain ⟨pivot, suff, hrest_eq⟩ : ∃ pivot suff, aligned.drop j = pivot :: suff :=
      List.exists_cons_of_ne_nil fun hemp => by
        have hlen := congrArg List.length hemp
        simp only [List.length_drop, List.length_nil] at hlen
        omega
    have hwpivot : w ∈ pivot.sub.verts := by
      have h0 : (aligned.drop j)[0]'(by rw [hrest_eq]; simp) = aligned[j]'hj_lt := by
        simp [List.getElem_drop]
      rw [show pivot = aligned[j]'hj_lt by simpa [hrest_eq] using h0]
      exact of_decide_eq_true (List.findIdx_getElem (w := hj_lt))
    set rf : Blossom n → Fin n → Blossom n := fun sub target =>
      if h : sub.treeSize < (Blossom.node weight head tail).treeSize then reroot sub target else sub
    have hrf_spec : ∀ s ∈ aligned, ∀ target ∈ s.sub.verts,
        (rf s.sub target).verts = s.sub.verts ∧ (rf s.sub target).base = target ∧
        (rf s.sub target).StructValid ∧
        (rf s.sub target).oddSetEntries.Perm s.sub.oddSetEntries ∧
        ∀ x ∈ (rf s.sub target).allEdges, x ∈ s.sub.allEdges ∨ (x.2, x.1) ∈ s.sub.allEdges := by
      intro s hs target htarg
      obtain ⟨t, ht, hts⟩ := List.mem_map.mp (haligned_perm.subset (List.mem_map_of_mem hs))
      have hsz : s.sub.treeSize < (Blossom.node weight head tail).treeSize :=
        hts ▸ treeSize_sub_lt_node_of_mem weight head tail ht
      rw [show rf s.sub target = reroot s.sub target from dite_eq_left hsz]
      exact reroot_spec (haligned_sub s hs) htarg
    have hreroot_eq : reroot (Blossom.node weight head tail) w =
        Blossom.node weight ⟨rf pivot.sub w, pivot.edge⟩
          (suff ++ rerootEvenPrefix rf (aligned.take j)) := by
      rw [reroot]
      change (match aligned.drop j with
        | [] => Blossom.node weight head tail
        | pivot :: suff =>
            Blossom.node weight ⟨rf pivot.sub w, pivot.edge⟩
              (suff ++ rerootEvenPrefix rf (aligned.take j))) = _
      rw [hrest_eq]
    rw [hreroot_eq]
    exact reroot_node_combine haligned_perm haligned_len haligned_sub
      (pairwise_disjoint_of_map_sub_perm haligned_perm hdisj) haligned_align
      haligned_odd haligned_edges hj_lt hj_even hrest_eq hwpivot hrf_spec htail_ge
termination_by b => b.treeSize
decreasing_by exact hsz

/-- Rerooting preserves the blossom's vertex set. -/
theorem verts_reroot {b : Blossom n} (hb : b.StructValid) {w : Fin n} (hw : w ∈ b.verts) :
    (b.reroot w).verts = b.verts :=
  (reroot_spec hb hw).1

/-- Rerooting moves the blossom's base to `w`. -/
theorem base_reroot {b : Blossom n} (hb : b.StructValid) {w : Fin n} (hw : w ∈ b.verts) :
    (b.reroot w).base = w :=
  (reroot_spec hb hw).2.1

/-- Rerooting preserves structural validity. -/
theorem structValid_reroot {b : Blossom n} (hb : b.StructValid) {w : Fin n} (hw : w ∈ b.verts) :
    (b.reroot w).StructValid :=
  (reroot_spec hb hw).2.2.1

/-- Rerooting preserves the multiset of odd-cut duals carried by `b`. -/
theorem oddSetEntries_reroot_perm {b : Blossom n} (hb : b.StructValid) {w : Fin n}
    (hw : w ∈ b.verts) :
    (b.reroot w).oddSetEntries.Perm b.oddSetEntries :=
  (reroot_spec hb hw).2.2.2.1

/-- Rerooting preserves any symmetric edge property (such as dual tightness) on `b.allEdges`. -/
theorem allEdges_reroot_symm {b : Blossom n} (hb : b.StructValid) {w : Fin n} (hw : w ∈ b.verts)
    {P : Fin n × Fin n → Prop} (hsymm : ∀ u v, P (u, v) → P (v, u))
    (hP : ∀ e ∈ b.allEdges, P e) :
    ∀ e ∈ (b.reroot w).allEdges, P e := by
  intro e he
  rcases (reroot_spec hb hw).2.2.2.2 e he with h | h
  · exact hP e h
  · exact hsymm e.2 e.1 (hP (e.2, e.1) h)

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
  exact ⟨hb, base_reroot hb h1, (verts_reroot hb h1).trans hv, structValid_reroot hb h1⟩

end Blossom

end Cslib.Algorithms.Lean.Matching
