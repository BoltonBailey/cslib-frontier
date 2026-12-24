/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.Range
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Flat Arena Representation, Traversal, and Matching Readout for Edmonds' Blossom Algorithm

This module defines a flat, non-inductive arena representation (`FlatSlot`, `FlatNode`, `FlatEntry`,
`FlatPhaseState`) for Edmonds' weighted blossom algorithm together with framed multi-tape Turing
machine encodings and polynomial-time computability certificates (`ComputableInPolyTime`) for
initialization (`flatInitState`), arena traversal (`flatBase`, `flatAllSubNodes`, `flatVerts`,
`flatOddSlotEdges`), and full matching readout (`flatInternalMatching`, `flatFullMatching`).

Every inner traversal loop (`flatBase`, `flatAllSubNodes`) is guarded to be **unconditionally**
polynomial-time on arbitrary `FlatPhaseState` values, so downstream phase transitions can invoke
them unconditionally inside `ComputableInPolyTime.iterateWith_spec`.

This module is the foundational flat-arena layer of Milestone 4 in the polynomial-time weighted
blossom matching effort (tracking issue #20970). The primal-dual phase transitions and
`flatPhaseStep` certificate, simulation/correctness against the inductive `PhaseState`, iterated
`encFlatPhaseState` size bounds, and the end-to-end polynomial-time weighted matching certificate
follow in subsequent modules.

## Main definitions

* `Cslib.Complexity.Matching.FlatSlot`, `FlatNode`, `FlatEntry`, `FlatPhaseState`: flat arena
  structures and their encodings (`encFlatSlot`, `encFlatNode`, `encFlatEntry`,
  `encFlatPhaseState`).
* `Cslib.Complexity.Matching.flatInitState`: initial flat primal-dual state on `n` vertices.
* `Cslib.Complexity.Matching.flatBase`, `flatAllSubNodes`, `flatVerts`, `flatOddSlotEdges`,
  `flatInternalMatching`, `flatFullMatching`: flat blossom traversal and matching readout.

## Main results

* `Cslib.Complexity.Matching.computableInPolyTime_flatInitState`
* `Cslib.Complexity.Matching.computableInPolyTime_flatBase`
* `Cslib.Complexity.Matching.computableInPolyTime_flatAllSubNodes`
* `Cslib.Complexity.Matching.computableInPolyTime_flatVerts`
* `Cslib.Complexity.Matching.computableInPolyTime_flatOddSlotEdges`
* `Cslib.Complexity.Matching.computableInPolyTime_flatFullMatching`

## References

* [J. Edmonds, *Maximum matching and a polyhedron with 0,1-vertices*][Edmonds1965]
* [B. Korte, J. Vygen, *Combinatorial Optimization: Theory and Algorithms*][KorteVygen2018],
  Chapter 11.
-/

public section

namespace Cslib.Complexity.Matching

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Flat arena data structures and encodings -/

/-- A cycle slot in the flat blossom arena: child node ID, exit vertex, and next entry vertex
(all unary indices). -/
structure FlatSlot where
  /-- Node index in `FlatPhaseState.nodes`. -/
  child : ℕ
  /-- Exit vertex inside `child`. -/
  exitVert : ℕ
  /-- Entry vertex inside the following slot in the cycle. -/
  nextEntry : ℕ
  deriving DecidableEq

/-- Framed slot encoding: unary `child`, unary `exitVert`, and unary `nextEntry`. -/
enc_structure encFlatSlot : FlatSlot where
  child : encUnary, exitVert : encUnary, nextEntry : encUnary

/-- Default fallback slot. -/
@[expose] def defaultFlatSlot : FlatSlot := ⟨0, 0, 0⟩

/-- A node in the flat blossom arena: either a singleton leaf (`isLeaf = true`, vertex `vert`) or
a non-trivial contracted blossom (`isLeaf = false`, binary dual `weight`, and cycle `slots`). -/
structure FlatNode where
  /-- Whether this node is a singleton leaf. -/
  isLeaf : Bool
  /-- Vertex index (for leaves). -/
  vert : ℕ
  /-- Nonnegative dual weight (for non-trivial blossoms, encoded in binary). -/
  weight : ℕ
  /-- Odd-cycle sub-blossom slots (for non-trivial blossoms). -/
  slots : List FlatSlot
  deriving DecidableEq

/-- Framed node encoding: boolean tag, unary vertex, binary weight, and unary slot list. -/
enc_structure encFlatNode : FlatNode where
  isLeaf : encBool, vert : encUnary, weight : encNat, slots : (encList encFlatSlot)

/-- Default fallback node. -/
@[expose] def defaultFlatNode : FlatNode := ⟨true, 0, 0, []⟩

/-- A top-level alternating-forest entry referencing a root node ID in `nodes`.
Labels are coded as `0 = outer`, `1 = inner`, `2 = free`. -/
structure FlatEntry where
  /-- Root node ID in `FlatPhaseState.nodes`. -/
  nodeId : ℕ
  /-- Label code (`0 = outer`, `1 = inner`, `2 = free`). -/
  label : ℕ
  /-- Parent tree edge `(u, v)` if non-root. -/
  parentEdge : Option (ℕ × ℕ)
  deriving DecidableEq

/-- Framed entry encoding: unary `nodeId`, unary `label`, and silent-option unary-pair
`parentEdge`. -/
enc_structure encFlatEntry : FlatEntry where
  nodeId : encUnary, label : encUnary,
  parentEdge : (encSilentOption (encProd encUnary encUnary))

/-- Default fallback entry. -/
@[expose] def defaultFlatEntry : FlatEntry := ⟨0, 2, none⟩

/-- Flat primal-dual phase state for Edmonds' weighted blossom algorithm. -/
structure FlatPhaseState where
  /-- Append-only (in-place rerootable) arena of leaf and blossom nodes. -/
  nodes : List FlatNode
  /-- Signed binary vertex potentials of length `n`. -/
  vertexPot : List ℤ
  /-- Top-level alternating-forest entries. -/
  entries : List FlatEntry
  /-- External matching edges between top-level bases. -/
  extMatch : List (ℕ × ℕ)
  deriving DecidableEq

/-- Framed flat phase state encoding: node list, binary signed `vertexPot`, entry list, and
unary-pair `extMatch`. -/
enc_structure encFlatPhaseState : FlatPhaseState where
  nodes : (encList encFlatNode),
  vertexPot : (encList encIntBin),
  entries : (encList encFlatEntry),
  extMatch : (encList (encProd encUnary encUnary))

/-! ### Initial state and arena traversal (`flatBase`, `flatAllSubNodes`, `flatVerts`) -/

/-- Initial flat primal-dual state on `n` vertices. -/
@[expose] def flatInitState (n : ℕ) : FlatPhaseState where
  nodes := (List.range n).map fun v => ⟨true, v, 0, []⟩
  vertexPot := List.replicate n (0 : ℤ)
  entries := (List.range n).map fun v => ⟨v, 0, none⟩
  extMatch := []

@[fun_prop]
theorem computableInPolyTime_flatInitState :
    ComputableInPolyTime flatInitState encUnary encFlatPhaseState := by
  polytime [flatInitState]

/-- One step downward to the head child in `nodes`: leaves and out-of-range IDs are fixed points,
and an empty non-leaf falls back to `defaultFlatSlot.child = 0`. Kept `@[expose]` because the
Milestone 4b simulation layer (`BlossomSim`) proves `flatBase` agreement by induction on iterates
of `flatBaseStep`. -/
@[expose] def flatBaseStep (nodes : List FlatNode) (id : ℕ) : ℕ :=
  let nd := nodes.getD id defaultFlatNode
  if nd.isLeaf then id else (nd.slots.headD defaultFlatSlot).child

/-- Base vertex of node `id` in `nodes`, iterating `flatBaseStep` `n` times and returning the final
node's stored `vert` field (`0` if out of range, or the non-leaf's stored `vert` if fuel runs out
before reaching a leaf; empty non-leaf slots step to child `0`). On a well-formed descending
blossom tree with fuel `n` at least the tree height, this reaches the unique base leaf. -/
@[expose] def flatBase (nodes : List FlatNode) (n id : ℕ) : ℕ :=
  (nodes.getD ((flatBaseStep nodes)^[n] id) defaultFlatNode).vert

private theorem flatBaseStep_le (nodes : List FlatNode) (id : ℕ) :
    flatBaseStep nodes id ≤ max id (encList encFlatNode nodes).length := by
  unfold flatBaseStep
  by_cases hid : id < nodes.length
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hid, Option.getD_some]
    split_ifs
    · exact le_max_left _ _
    · have hnd := SizedListEncoding.length_elem_le (encA := encFlatNode)
        (encL := encList encFlatNode) nodes (nodes[id]'hid) (List.getElem_mem hid)
      cases hs : (nodes[id]'hid).slots with
      | nil => simp [defaultFlatSlot]
      | cons s ss =>
        simp only [List.headD_cons]
        have hsle := SizedListEncoding.length_elem_le (encA := encFlatSlot)
          (encL := encList encFlatSlot) (nodes[id]'hid).slots s
          (by rw [hs]; exact List.mem_cons_self)
        have h1 : (encFlatSlot s).length ≤ (encList encFlatNode nodes).length :=
          hsle.trans ((encFlatNode_slots_length_le (nodes[id]'hid)).trans hnd)
        have h2 : s.child ≤ (encFlatSlot s).length :=
          (by enc_len : s.child ≤ (encUnary s.child).length).trans (encFlatSlot_child_length_le s)
        exact (h2.trans h1).trans (le_max_right _ _)
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hid), defaultFlatNode]

private theorem flatBaseStep_iter_le (nodes : List FlatNode) (id : ℕ) (i : ℕ) :
    (flatBaseStep nodes)^[i] id ≤ max id (encList encFlatNode nodes).length := by
  induction i with
  | zero => exact le_max_left _ _
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (flatBaseStep_le nodes _).trans (max_le ih (le_max_right _ _))

@[fun_prop]
theorem computableInPolyTime_flatBase {γ : Type} {encIn : γ ↪ List Bool}
    {nodes : γ → List FlatNode} {n id : γ → ℕ}
    (hnodes : ComputableInPolyTime nodes encIn (encList encFlatNode))
    (hn : ComputableInPolyTime n encIn encUnary)
    (hid : ComputableInPolyTime id encIn encUnary) :
    ComputableInPolyTime (fun x => flatBase (nodes x) (n x) (id x)) encIn encUnary := by
  have hstep : ComputableInPolyTime (fun p : List FlatNode × ℕ => flatBaseStep p.1 p.2)
      (encProd (encList encFlatNode) encUnary) encUnary := by
    polytime [flatBaseStep, defaultFlatNode, defaultFlatSlot]
  have hiter : ComputableInPolyTime (fun x => (flatBaseStep (nodes x))^[n x] (id x))
      encIn encUnary := by
    refine iterateWith hnodes hn hid hstep
      (bound := fun x => 2 * (id x + (encList encFlatNode (nodes x)).length) + 1)
      (by growth_poly [hnodes, hid]) fun x i _ => ?_
    have hle := flatBaseStep_iter_le (nodes x) (id x) i
    enc_len
  polytime [flatBase, defaultFlatNode]

/-- One guarded DFS worklist step on `(done, stack)`: pops the head ID `k`, appends `k` to
`done` when `k < nodes.length` and `k ∉ done`, pushes reversed non-leaf children satisfying the
strictly descending guard `c < k` and `c ∉ done`, and deduplicates the stack via `List.dedup`
(which keeps the last occurrence on shared children). Kept `@[expose]` because the Milestone 4b
simulation layer (`BlossomSim`) proves `flatAllSubNodes` agreement by induction on iterates of
`flatSubNodesStep`. -/
@[expose] def flatSubNodesStep (nodes : List FlatNode) (st : List ℕ × List ℕ) :
    List ℕ × List ℕ :=
  if st.2.isEmpty then st
  else
    let k := st.2.headD 0
    let rest := st.2.tail
    if k < nodes.length && !(st.1.contains k) then
      let nd := nodes.getD k defaultFlatNode
      let children :=
        if nd.isLeaf then []
        else (nd.slots.reverse.map FlatSlot.child).filter fun c =>
          decide (c < k) && !(st.1.contains c)
      (st.1 ++ [k], (children ++ rest).dedup)
    else (st.1, rest)

/-- Iterates `flatSubNodesStep` for `2 * n` steps starting from `([], [id])` (or `([], [])` when
`id ≥ nodes.length`), returning the visited list `done`. Every visited ID satisfies `< nodes.length`
without duplicates, forward children (`c ≥ k`) are skipped, and `n = 0` always yields `[]`. On a
well-formed descending disjoint blossom tree with `treeSize ≤ 2 * n`, this collects all reachable
node IDs in exact right-to-left DFS preorder. -/
@[expose] def flatAllSubNodes (nodes : List FlatNode) (n id : ℕ) : List ℕ :=
  let init : List ℕ × List ℕ := ([], if id < nodes.length then [id] else [])
  ((flatSubNodesStep nodes)^[2 * n] init).1

@[fun_prop]
theorem computableInPolyTime_flatAllSubNodes {γ : Type} {encIn : γ ↪ List Bool}
    {nodes : γ → List FlatNode} {n id : γ → ℕ}
    (hnodes : ComputableInPolyTime nodes encIn (encList encFlatNode))
    (hn : ComputableInPolyTime n encIn encUnary)
    (hid : ComputableInPolyTime id encIn encUnary) :
    ComputableInPolyTime (fun x => flatAllSubNodes (nodes x) (n x) (id x))
      encIn (encList encUnary) := by
  have hstep : ComputableInPolyTime
      (fun p : List FlatNode × (List ℕ × List ℕ) => flatSubNodesStep p.1 p.2)
      (encProd (encList encFlatNode) (encProd (encList encUnary) (encList encUnary)))
      (encProd (encList encUnary) (encList encUnary)) := by
    polytime [flatSubNodesStep, defaultFlatNode]
  have hinit : ComputableInPolyTime
      (fun x => (([] : List ℕ), if id x < (nodes x).length then [id x] else []))
      encIn (encProd (encList encUnary) (encList encUnary)) := by
    polytime
  have hiter : ComputableInPolyTime
      (fun x => (flatSubNodesStep (nodes x))^[2 * n x]
        ([], if id x < (nodes x).length then [id x] else []))
      encIn (encProd (encList encUnary) (encList encUnary)) := by
    refine (iterateWith_spec hnodes (by polytime) hinit hstep
      (fun x _ st => st.1.Nodup ∧ (∀ k ∈ st.1, k < (nodes x).length) ∧
        st.2.Nodup ∧ (∀ k ∈ st.2, k < (nodes x).length))
      (fun x => by
        refine ⟨List.nodup_nil, (fun _ h => by cases h), ?_, ?_⟩
        · split_ifs <;> simp
        · intro k hk; split_ifs at hk with hlt
          · simp only [List.mem_singleton] at hk; omega
          · cases hk)
      (fun x _ st _ hinv => by
        obtain ⟨hd_nd, hd_lt, hs_nd, hs_lt⟩ := hinv
        rcases st with ⟨done, stack⟩
        dsimp only at hd_nd hd_lt hs_nd hs_lt
        simp only [flatSubNodesStep]
        cases stack with
        | nil => exact ⟨hd_nd, hd_lt, hs_nd, hs_lt⟩
        | cons k rest =>
          have hk_lt : k < (nodes x).length := hs_lt k List.mem_cons_self
          have hrest_nd : rest.Nodup := (List.nodup_cons.mp hs_nd).2
          have hrest_lt : ∀ m ∈ rest, m < (nodes x).length :=
            fun m hm => hs_lt m (List.mem_cons_of_mem _ hm)
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
            List.tail_cons, hk_lt, decide_true, Bool.true_and]
          by_cases hmem : done.contains k = true
          · simp only [hmem, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact ⟨hd_nd, hd_lt, hrest_nd, hrest_lt⟩
          · have hmem_f : done.contains k = false := Bool.eq_false_iff.mpr hmem
            have hk_not : k ∉ done := by simpa using hmem_f
            simp only [hmem_f, Bool.not_false, ↓reduceIte]
            refine ⟨?_, ?_, List.nodup_dedup _, ?_⟩
            · rw [List.nodup_append]
              exact ⟨hd_nd, List.nodup_singleton k, fun a ha b hb => by
                simp only [List.mem_singleton] at hb; subst hb
                exact fun hab => hk_not (hab ▸ ha)⟩
            · intro m hm
              rcases List.mem_append.mp hm with hm | hm
              · exact hd_lt m hm
              · simp only [List.mem_singleton] at hm; exact hm ▸ hk_lt
            · intro m hm
              rw [List.mem_dedup, List.mem_append] at hm
              rcases hm with hm | hm
              · by_cases hleaf : ((nodes x).getD k defaultFlatNode).isLeaf = true
                · simp only [hleaf, ↓reduceIte] at hm; cases hm
                · simp only [hleaf] at hm
                  have hcond := (List.mem_filter.mp hm).2
                  exact Nat.lt_trans (of_decide_eq_true (Bool.and_eq_true_iff.mp hcond).1) hk_lt
              · exact hrest_lt m hm)
      (size := fun x =>
        let M := (encList encFlatNode (nodes x)).length
        4 * (M * (2 * M + 1)) + 4)
      (by growth_poly [hnodes])
      (fun x _ st _ hinv => by
        have hlen_le : (nodes x).length ≤ (encList encFlatNode (nodes x)).length :=
          length_le_length_encList encFlatNode (nodes x)
        have h1 := length_encList_unary_le
          ((List.length_le_of_nodup_lt hinv.1 hinv.2.1).trans hlen_le)
          (fun k hk => Nat.le_of_lt (lt_of_lt_of_le (hinv.2.1 k hk) hlen_le))
        have h2 := length_encList_unary_le
          ((List.length_le_of_nodup_lt hinv.2.2.1 hinv.2.2.2).trans hlen_le)
          (fun k hk => Nat.le_of_lt (lt_of_lt_of_le (hinv.2.2.2 k hk) hlen_le))
        enc_len)).1
  polytime [flatAllSubNodes]

/-- Leaf `vert` fields among `flatAllSubNodes nodes n id`. On a well-formed descending disjoint
tree with sufficient fuel (`treeSize ≤ 2 * n`), this lists all vertices of the blossom; at zero
fuel (`n = 0`), it returns `[]` even on a valid leaf. -/
@[expose] def flatVerts (nodes : List FlatNode) (n id : ℕ) : List ℕ :=
  ((flatAllSubNodes nodes n id).filter fun k => (nodes.getD k defaultFlatNode).isLeaf).map
    fun k => (nodes.getD k defaultFlatNode).vert

@[fun_prop]
theorem computableInPolyTime_flatVerts {γ : Type} {encIn : γ ↪ List Bool}
    {nodes : γ → List FlatNode} {n id : γ → ℕ}
    (hnodes : ComputableInPolyTime nodes encIn (encList encFlatNode))
    (hn : ComputableInPolyTime n encIn encUnary)
    (hid : ComputableInPolyTime id encIn encUnary) :
    ComputableInPolyTime (fun x => flatVerts (nodes x) (n x) (id x))
      encIn (encList encUnary) := by
  polytime [flatVerts, defaultFlatNode]

/-- Odd-position cycle matching edges extracted from a blossom ring's `tail` (`head :: tail`):
positions `0, 2, …` in `tail` correspond to odd positions `1, 3, …` of the full ring, with any
unpaired final slot dropped by `tail.length / 2`. -/
@[expose] def flatOddSlotEdges (tail : List FlatSlot) : List (ℕ × ℕ) :=
  (List.range (tail.length / 2)).map fun k =>
    let s := tail.getD (2 * k) defaultFlatSlot
    (s.exitVert, s.nextEntry)

@[fun_prop]
theorem computableInPolyTime_flatOddSlotEdges {γ : Type} {encIn : γ ↪ List Bool}
    {tail : γ → List FlatSlot}
    (htail : ComputableInPolyTime tail encIn (encList encFlatSlot)) :
    ComputableInPolyTime (fun x => flatOddSlotEdges (tail x))
      encIn (encList (encProd encUnary encUnary)) := by
  polytime [flatOddSlotEdges, defaultFlatSlot]

/-- Internal matching edges collected from `(flatAllSubNodes nodes n id).reverse` by taking
`flatOddSlotEdges nd.slots.tail` at each visited non-leaf node. On a well-formed descending
disjoint tree with sufficient fuel (`treeSize ≤ 2 * n`), reversing right-to-left preorder visits
children before parents in left-to-right order. -/
@[expose] def flatInternalMatching (nodes : List FlatNode) (n id : ℕ) : List (ℕ × ℕ) :=
  (flatAllSubNodes nodes n id).reverse.flatMap fun k =>
    let nd := nodes.getD k defaultFlatNode
    if nd.isLeaf then [] else flatOddSlotEdges nd.slots.tail

/-- Full matching readout from `st`: retains `st.extMatch` verbatim and appends
`flatInternalMatching st.nodes n fe.nodeId` for each top-level entry `fe ∈ st.entries`. -/
@[expose] def flatFullMatching (n : ℕ) (st : FlatPhaseState) : List (ℕ × ℕ) :=
  st.extMatch ++ st.entries.flatMap fun fe => flatInternalMatching st.nodes n fe.nodeId

@[fun_prop]
theorem computableInPolyTime_flatFullMatching :
    ComputableInPolyTime (fun p : ℕ × FlatPhaseState => flatFullMatching p.1 p.2)
      (encProd encUnary encFlatPhaseState) (encList (encProd encUnary encUnary)) := by
  polytime [flatFullMatching, flatInternalMatching, defaultFlatNode]

/-! ### Checked boundary witnesses -/

/-- Totalization and guard boundaries:
* On an empty arena, `flatBase` falls back to vertex `0` and `flatAllSubNodes` yields `[]`.
* A forward child (`child = 1 ≥ 0 = k`) is rejected by the descending-ID guard even with ample
  fuel (`n = 4`), so `flatAllSubNodes` visits only root `0`.
* At zero fuel (`n = 0`), `flatVerts` returns `[]` even on a valid leaf node. -/
private example :
    flatBase [] 0 9 = 0 ∧
    flatAllSubNodes [] 0 9 = [] ∧
    flatAllSubNodes [⟨false, 0, 0, [⟨1, 0, 0⟩]⟩, ⟨true, 0, 0, []⟩] 4 0 = [0] ∧
    flatVerts [⟨true, 0, 0, []⟩] 0 0 = [] := by decide

end Cslib.Complexity.Matching
