/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Matching.Blossom.Algorithm
public import CslibFrontier.Computability.Complexity.Problems.Matching.BlossomFlatSteps
public import CslibFrontier.Computability.Complexity.Problems.TSP.Approximation
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Foundations.Data.List.Finset
import CslibFrontier.Foundations.Data.List.LookupBEq

/-!
# Simulation Between Flat Arena Operations and Edmonds' Weighted Blossom Algorithm

This module proves exact step-by-step simulation between the flat arena operations in
`CslibFrontier.Computability.Complexity.Problems.Matching.BlossomFlat` / `BlossomFlatSteps` and the
mathematical primal-dual blossom algorithm in
`CslibFrontier.Algorithms.Lean.Matching.Blossom.Algorithm`.

## Main definitions

* `Cslib.Complexity.Matching.subIds`: DFS preorder list of reachable node IDs in a flat arena.
* `Cslib.Complexity.Matching.TreeNode`: inductive correspondence between an arena node `id` and a
  `Blossom n` with strictly decreasing child IDs and pairwise disjoint child subtrees.
* `Cslib.Complexity.Matching.encodeLabel`, `RepEntry`, `RepOuterFreeCand`: flat/inductive label,
  forest-entry, and outer–free candidate correspondences.
* `Cslib.Complexity.Matching.RepState`: representation invariant linking `FlatPhaseState` to
  `PhaseState D.length`, including arena bounds for polynomial encoded size.

## Main results

* `Cslib.Complexity.Matching.repState_initState`: `flatInitState n` represents
  `PhaseState.initState n`.
* `Cslib.Complexity.Matching.TreeNode.flatBase_eq_base`, `TreeNode.flatAllSubNodes_eq_subIds`,
  `TreeNode.flatVerts_contains`, `TreeNode.flatInternalMatching_eq`, `TreeNode.flatOddContrib_eq`:
  exact flat traversal.
* `Cslib.Complexity.Matching.flatFullMatching_eq`, `flatFindExpandIdx_eq`,
  `flatFindTightOuterOuter_eq`, `flatFindTightOuterFree_spec`, `flatComputeDualDelta_eq`,
  `flatRootPath_eq`, `removeMatchingEdges_map_val`: exact flat queries, search, and matching
  edge removal.
* `Cslib.Complexity.Matching.repState_growStep`, `repState_dualStep`: `flatGrowStep` and
  `flatDualStep` simulate `PhaseState.growStep` and `PhaseState.dualStep`.

## References

* [J. Edmonds, *Maximum matching and a polyhedron with 0,1-vertices*][Edmonds1965]
* [B. Korte, J. Vygen, *Combinatorial Optimization: Theory and Algorithms*][KorteVygen2018],
  Chapter 11.
-/

public section

namespace Cslib.Complexity.Matching

open Cslib.Algorithms.Lean.Matching Cslib.Algorithms.Lean.VertexCover Cslib.Complexity.TSP

/-! ### `flatSymmDist` and matrix maximum bridges -/

theorem flatSymmDist_eq_symmCost (D : List (List ℕ)) (u v : Fin D.length) :
    flatSymmDist D u.val v.val = symmCost (finDist D) u v := by
  simp only [flatSymmDist, symmCost, finDist]

theorem symmCost_finDist_le_listMax (D : List (List ℕ)) (u v : Fin D.length) :
    symmCost (finDist D) u v ≤ Turing.MultiTapeTM.listMax (Turing.MultiTapeTM.listMax id) D :=
  symmCost_le (fun a b => by
    simp only [finDist, Cslib.Complexity.TSP.dist, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem a.isLt, Option.getD_some]
    cases hval : (D[a.val]'a.isLt)[b.val]? with
    | none => simp
    | some w =>
      exact (Turing.MultiTapeTM.le_listMax (f := id) (List.mem_of_getElem? hval)).trans
        (Turing.MultiTapeTM.le_listMax (f := Turing.MultiTapeTM.listMax id)
          (List.getElem_mem a.isLt))) u v

/-! ### Arena DFS IDs and inductive `TreeNode` correspondence -/

/-- Right-to-left DFS preorder list of reachable node IDs from `id` in `nodes`, following strictly
decreasing child pointers `s.child < id`. Reversing this list yields left-to-right post-order. -/
def subIds (nodes : List FlatNode) (id : ℕ) : List ℕ :=
  match nodes[id]? with
  | none => []
  | some nd =>
    if nd.isLeaf then [id]
    else id :: (nd.slots.reverse.attach.flatMap fun ⟨s, _⟩ =>
      if _h : s.child < id then subIds nodes s.child else [])
termination_by id
decreasing_by exact _h

/-- Inductive correspondence between arena node `id` in `nodes` and blossom tree `b : Blossom n`. -/
inductive TreeNode (nodes : List FlatNode) (n : ℕ) : ℕ → Blossom n → Prop where
  | leaf {id : ℕ} {v : Fin n} (hid : id < nodes.length)
      (hnd : nodes[id]'hid = ⟨true, v.val, 0, []⟩) :
      TreeNode nodes n id (.leaf v)
  | node {id w : ℕ} {head : BlossomSlot (Blossom n) n}
      {tail : List (BlossomSlot (Blossom n) n)} {fslots : List FlatSlot}
      (hid : id < nodes.length)
      (hnd : nodes[id]'hid = ⟨false, 0, w, fslots⟩)
      (hlen : fslots.length = (head :: tail).length)
      (hfields : ∀ (i : ℕ) (h₁ : i < fslots.length) (h₂ : i < (head :: tail).length),
        (fslots[i]'h₁).child < id ∧
        (fslots[i]'h₁).exitVert = ((head :: tail)[i]'h₂).edge.exitVert.val ∧
        (fslots[i]'h₁).nextEntry = ((head :: tail)[i]'h₂).edge.nextEntry.val)
      (hchild : ∀ (i : ℕ) (h₁ : i < fslots.length) (h₂ : i < (head :: tail).length),
        TreeNode nodes n (fslots[i]'h₁).child ((head :: tail)[i]'h₂).sub)
      (hdisj : (fslots.map fun s => subIds nodes s.child).Pairwise List.Disjoint) :
      TreeNode nodes n id (.node w head tail)

namespace TreeNode

theorem id_lt {nodes : List FlatNode} {n id : ℕ} {b : Blossom n}
    (ht : TreeNode nodes n id b) : id < nodes.length := by
  cases ht with
  | leaf hid _ => exact hid
  | node hid _ _ _ _ _ => exact hid

theorem subIds_leaf {nodes : List FlatNode} {id v : ℕ} (hid : id < nodes.length)
    (hnd : nodes[id]'hid = ⟨true, v, 0, []⟩) :
    subIds nodes id = [id] := by
  rw [subIds, List.getElem?_eq_getElem hid, hnd]
  simp

theorem subIds_node {nodes : List FlatNode} {id w : ℕ} {fslots : List FlatSlot}
    (hid : id < nodes.length) (hnd : nodes[id]'hid = ⟨false, 0, w, fslots⟩)
    (hlt : ∀ s ∈ fslots, s.child < id) :
    subIds nodes id = id :: fslots.reverse.flatMap (fun s => subIds nodes s.child) := by
  rw [subIds, List.getElem?_eq_getElem hid, hnd]
  simp only [Bool.false_eq_true, ↓reduceIte, List.cons.injEq, true_and]
  have : ∀ (l : List FlatSlot) (hl : ∀ s ∈ l, s.child < id),
      (l.attach.flatMap fun ⟨s, _⟩ => if _h : s.child < id then subIds nodes s.child else []) =
      l.flatMap (fun s => subIds nodes s.child) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons s ls ih =>
      intro hl
      simp only [List.attach_cons, List.flatMap_cons, List.flatMap_map,
        dite_eq_left (hl s List.mem_cons_self)]
      exact congrArg (subIds nodes s.child ++ ·) (ih fun t ht => hl t (List.mem_cons_of_mem _ ht))
  exact this fslots.reverse fun s hs => hlt s (List.mem_reverse.mp hs)

theorem subIds_eq_of_node {nodes : List FlatNode} {n id w : ℕ}
    {head : BlossomSlot (Blossom n) n} {tail : List (BlossomSlot (Blossom n) n)}
    {fslots : List FlatSlot} (hid : id < nodes.length)
    (hnd : nodes[id]'hid = ⟨false, 0, w, fslots⟩)
    (hlen : fslots.length = (head :: tail).length)
    (hfields : ∀ (i : ℕ) (h₁ : i < fslots.length) (h₂ : i < (head :: tail).length),
      (fslots[i]'h₁).child < id ∧
      (fslots[i]'h₁).exitVert = ((head :: tail)[i]'h₂).edge.exitVert.val ∧
      (fslots[i]'h₁).nextEntry = ((head :: tail)[i]'h₂).edge.nextEntry.val) :
    subIds nodes id = id :: fslots.reverse.flatMap (fun s => subIds nodes s.child) := by
  refine subIds_node hid hnd fun s hs => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
  exact (hfields i hi (hlen ▸ hi)).1

theorem mem_subIds_le {nodes : List FlatNode} {n id : ℕ} {b : Blossom n}
    (ht : TreeNode nodes n id b) :
    ∀ k ∈ subIds nodes id, k ≤ id ∧ k < nodes.length := by
  induction ht with
  | leaf hid hnd =>
    rw [subIds_leaf hid hnd]
    intro k hk
    simp only [List.mem_singleton] at hk
    subst hk
    exact ⟨le_rfl, hid⟩
  | node hid hnd hlen hfields _ _ ih =>
    rw [subIds_eq_of_node hid hnd hlen hfields]
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact ⟨le_rfl, hid⟩
    · obtain ⟨s, hs, hks⟩ := List.mem_flatMap.mp hk
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mp hs)
      have h1 := ih i hi (hlen ▸ hi) k hks
      have hlt := (hfields i hi (hlen ▸ hi)).1
      exact ⟨by omega, h1.2⟩

theorem nodup_subIds {nodes : List FlatNode} {n id : ℕ} {b : Blossom n}
    (ht : TreeNode nodes n id b) : (subIds nodes id).Nodup := by
  induction ht with
  | leaf hid hnd =>
    rw [subIds_leaf hid hnd]
    exact List.nodup_singleton _
  | @node id _ _ _ fslots hid hnd hlen hfields hchild hdisj ih =>
    rw [subIds_eq_of_node hid hnd hlen hfields, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hmem
      obtain ⟨s, hs, hids⟩ := List.mem_flatMap.mp hmem
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mp hs)
      have hle := (mem_subIds_le (hchild i hi (hlen ▸ hi)) _ hids).1
      have hlt := (hfields i hi (hlen ▸ hi)).1
      omega
    · rw [List.nodup_flatMap]
      refine ⟨fun s hs => ?_, ?_⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mp hs)
        exact ih i hi (hlen ▸ hi)
      · have hrev : (fslots.reverse.map fun s => subIds nodes s.child).Pairwise List.Disjoint := by
          rw [List.map_reverse, List.pairwise_reverse]
          exact hdisj.imp fun h => h.symm
        exact (List.pairwise_map.mp hrev).imp fun h => h

theorem self_mem_subIds {nodes : List FlatNode} {n id : ℕ} {b : Blossom n}
    (ht : TreeNode nodes n id b) : id ∈ subIds nodes id := by
  cases ht with
  | leaf hid hnd => rw [subIds_leaf hid hnd]; exact List.mem_cons_self
  | node hid hnd hlen hfields _ _ =>
    rw [subIds_eq_of_node hid hnd hlen hfields]; exact List.mem_cons_self

theorem length_subIds_eq_treeSize {nodes : List FlatNode} {n id : ℕ} {b : Blossom n}
    (ht : TreeNode nodes n id b) : (subIds nodes id).length = b.treeSize := by
  induction ht with
  | @leaf id _ hid hnd =>
    rw [subIds_leaf hid hnd, Blossom.treeSize]
    rfl
  | @node id _ head tail fslots hid hnd hlen hfields _ _ ih =>
    rw [subIds_eq_of_node hid hnd hlen hfields, List.length_cons, Blossom.treeSize_node,
      List.length_flatMap, List.map_reverse, List.sum_reverse]
    have hmap : (fslots.map fun s => (subIds nodes s.child).length) =
        ((head :: tail).map fun s => s.sub.treeSize) := by
      apply List.ext_getElem (by simp [hlen])
      intro i hi _
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact ih i hi (hlen ▸ hi)
    rw [hmap]
    omega

theorem congr {nodes₁ nodes₂ : List FlatNode} {n id : ℕ} {b : Blossom n}
    (ht : TreeNode nodes₁ n id b)
    (heq : ∀ k ∈ subIds nodes₁ id, nodes₁[k]? = nodes₂[k]?) :
    TreeNode nodes₂ n id b ∧ subIds nodes₂ id = subIds nodes₁ id := by
  induction ht with
  | @leaf id _ hid hnd =>
    have hsub := subIds_leaf hid hnd
    have h0 := heq id (by rw [hsub]; exact List.mem_cons_self)
    rw [List.getElem?_eq_getElem hid] at h0
    have hid₂ : id < nodes₂.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h0
      cases h0
    rw [List.getElem?_eq_getElem hid₂, Option.some.injEq] at h0
    refine ⟨TreeNode.leaf hid₂ (h0.symm.trans hnd), ?_⟩
    rw [subIds_leaf hid₂ (h0.symm.trans hnd), hsub]
  | @node id w head tail fslots hid hnd hlen hfields _ hdisj ih =>
    have hsub := subIds_eq_of_node hid hnd hlen hfields
    have h0 := heq id (by rw [hsub]; exact List.mem_cons_self)
    rw [List.getElem?_eq_getElem hid] at h0
    have hid₂ : id < nodes₂.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h0
      cases h0
    rw [List.getElem?_eq_getElem hid₂, Option.some.injEq] at h0
    have hnd₂ : nodes₂[id]'hid₂ = ⟨false, 0, w, fslots⟩ := h0.symm.trans hnd
    have hch : ∀ (i : ℕ) (h₁ : i < fslots.length) (h₂ : i < (head :: tail).length),
        TreeNode nodes₂ n (fslots[i]'h₁).child ((head :: tail)[i]'h₂).sub ∧
        subIds nodes₂ (fslots[i]'h₁).child = subIds nodes₁ (fslots[i]'h₁).child := by
      intro i h₁ h₂
      refine ih i h₁ h₂ fun k hk => heq k ?_
      rw [hsub]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨fslots[i]'h₁, List.mem_reverse.mpr (List.getElem_mem h₁), hk⟩)
    have hmap_sub : (fslots.map fun s => subIds nodes₂ s.child) =
        (fslots.map fun s => subIds nodes₁ s.child) := by
      apply List.ext_getElem (by simp)
      intro i hi _
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact (hch i hi (hlen ▸ hi)).2
    refine ⟨TreeNode.node hid₂ hnd₂ hlen hfields (fun i h₁ h₂ => (hch i h₁ h₂).1)
      (hmap_sub ▸ hdisj), ?_⟩
    rw [subIds_eq_of_node hid₂ hnd₂ hlen hfields, hsub]
    congr 1
    exact List.flatMap_congr fun s hs => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mp hs)
      exact (hch i hi (hlen ▸ hi)).2

theorem append {nodes extra : List FlatNode} {n id : ℕ} {b : Blossom n}
    (ht : TreeNode nodes n id b) :
    TreeNode (nodes ++ extra) n id b ∧ subIds (nodes ++ extra) id = subIds nodes id :=
  ht.congr fun k hk => by
    have hlt := (ht.mem_subIds_le k hk).2
    rw [List.getElem?_eq_getElem hlt, List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]

/-! ### Exact simulation of `flatBase`, `flatAllSubNodes`, `flatVerts`, `flatInternalMatching` -/

private theorem treeSize_eq_card_add_nonTrivialCount {n : ℕ} :
    ∀ (b : Blossom n), b.StructValid → b.treeSize = b.verts.card + b.nonTrivialCount
  | .leaf v, _ => by
    simp [Blossom.treeSize, Blossom.verts_leaf, Blossom.nonTrivialCount]
  | .node w head tail, hb => by
    obtain ⟨_, hsub_val, hdisj, _, _⟩ := (Blossom.structValid_node_iff w head tail).mp hb
    have hnt : (Blossom.node w head tail).nonTrivialCount =
        1 + ((head :: tail).map fun s => s.sub.nonTrivialCount).sum := by
      rw [Blossom.nonTrivialCount]
      congr 2
      rw [List.map_attach_eq_pmap, List.pmap_eq_map]
    rw [Blossom.treeSize_node, hnt]
    have hcard : (Blossom.node w head tail).verts.card =
        ((head :: tail).map fun s => s.sub.verts.card).sum := by
      rw [Blossom.verts_node]
      have hp : ((head :: tail).map fun s => s.sub.verts).Pairwise Disjoint :=
        List.pairwise_map.mpr hdisj
      simpa only [List.map_map, Function.comp_def] using
        Cslib.ForMathlib.Finset.card_foldr_union_of_pairwise hp
    rw [hcard]
    have hsum : ((head :: tail).map fun s => s.sub.treeSize).sum =
        ((head :: tail).map fun s => s.sub.verts.card).sum +
        ((head :: tail).map fun s => s.sub.nonTrivialCount).sum := by
      have hcongr : ((head :: tail).map fun s => s.sub.treeSize) =
          ((head :: tail).map fun s => s.sub.verts.card + s.sub.nonTrivialCount) :=
        List.map_congr_left fun s hs => by
          have hsz := Blossom.sizeOf_sub_lt_node_of_mem w head tail hs
          exact treeSize_eq_card_add_nonTrivialCount s.sub (hsub_val s hs)
      rw [hcongr]
      induction (head :: tail) with
      | nil => simp
      | cons s ls ihs => simp only [List.map_cons, List.sum_cons]; omega
    omega
termination_by b => sizeOf b
decreasing_by simpa only [Blossom.node.sizeOf_spec] using hsz

theorem treeSize_le_two_mul_card {n : ℕ} {b : Blossom n} (hb : b.StructValid) :
    b.treeSize ≤ 2 * b.verts.card := by
  have hnt := Blossom.two_mul_nonTrivialCount_le_card hb
  have hts := treeSize_eq_card_add_nonTrivialCount b hb
  omega

theorem flatBaseStep_iter_eq {nodes : List FlatNode} {n id : ℕ} {b : Blossom n}
    (ht : TreeNode nodes n id b) :
    ∀ k, b.nonTrivialCount ≤ k →
      ∃ lid, (flatBaseStep nodes)^[k] id = lid ∧ lid < nodes.length ∧
        nodes[lid]? = some ⟨true, b.base.val, 0, []⟩ := by
  induction ht with
  | @leaf id v₀ hid hnd =>
    intro k hk
    clear hk
    have hfix : flatBaseStep nodes id = id := by
      simp only [flatBaseStep, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hid,
        Option.getD_some, hnd, ↓reduceIte]
    have hiter : (flatBaseStep nodes)^[k] id = id := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, hfix]
    exact ⟨id, hiter, hid, by rw [List.getElem?_eq_getElem hid, hnd, Blossom.base_leaf]⟩
  | @node id w head tail fslots hid hnd hlen _ _ _ ih =>
    intro k hk
    have hsz0 : 0 < fslots.length := by simp [hlen]
    have hstep : flatBaseStep nodes id = (fslots[0]'hsz0).child := by
      simp only [flatBaseStep, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hid,
        Option.getD_some, hnd, Bool.false_eq_true, ↓reduceIte, List.headD_eq_head?,
        List.head?_eq_getElem?, List.getElem?_eq_getElem hsz0, Option.getD_some]
    have hnt : (Blossom.node w head tail).nonTrivialCount =
        1 + ((head :: tail).map fun s => s.sub.nonTrivialCount).sum := by
      rw [Blossom.nonTrivialCount]
      congr 2
      rw [List.map_attach_eq_pmap, List.pmap_eq_map]
    cases k with
    | zero =>
      rw [hnt] at hk
      omega
    | succ k =>
      rw [Function.iterate_succ_apply, hstep]
      have hk' : head.sub.nonTrivialCount ≤ k := by
        have hle : head.sub.nonTrivialCount ≤
            ((head :: tail).map fun s => s.sub.nonTrivialCount).sum :=
          List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem List.mem_cons_self)
        omega
      have h0 := ih 0 hsz0 (by simp) k hk'
      simp only [List.getElem_cons_zero] at h0
      simpa only [Blossom.base_node] using h0

theorem flatBase_eq_base {nodes : List FlatNode} {n id : ℕ} {b : Blossom n}
    (ht : TreeNode nodes n id b) (hb : b.StructValid) :
    flatBase nodes n id = b.base.val := by
  have hnt : b.nonTrivialCount ≤ n := by
    have h1 := Blossom.two_mul_nonTrivialCount_le_card hb
    have h2 : b.verts.card ≤ n := by simpa using Finset.card_le_univ b.verts
    omega
  obtain ⟨lid, hiter, _, hget⟩ := ht.flatBaseStep_iter_eq n hnt
  simp only [flatBase, hiter, List.getD_eq_getElem?_getD, hget, Option.getD_some]

private theorem flatSubNodesStep_nil (nodes : List FlatNode) (done : List ℕ) (k : ℕ) :
    (flatSubNodesStep nodes)^[k] (done, []) = (done, []) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl

theorem flatSubNodesStep_iter_eq {nodes : List FlatNode} {n id : ℕ} {b : Blossom n}
    (ht : TreeNode nodes n id b) :
    ∀ (done rest : List ℕ),
      (∀ k ∈ subIds nodes id, k ∉ done ∧ k ∉ rest) → rest.Nodup →
      (flatSubNodesStep nodes)^[(subIds nodes id).length] (done, id :: rest) =
        (done ++ subIds nodes id, rest) := by
  induction ht with
  | @leaf id _ hid hnd =>
    intro done rest hdisj hnd_rest
    have hsub := subIds_leaf hid hnd
    have hcont : done.contains id = false := by
      simpa using (hdisj id (by rw [hsub]; exact List.mem_cons_self)).1
    rw [hsub, List.length_singleton, Function.iterate_one]
    simp only [flatSubNodesStep, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      List.headD_cons, List.tail_cons, hid, decide_true, hcont, Bool.not_false, Bool.and_true,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hid, Option.getD_some, hnd,
      List.nil_append, List.dedup_eq_self.mpr hnd_rest]
  | @node id _ _ _ fslots hid hnd hlen hfields hchild hdisj_ch ih =>
    intro done rest hdisj hnd_rest
    have hsub := subIds_eq_of_node hid hnd hlen hfields
    have hcont : done.contains id = false := by
      simpa using (hdisj id (by rw [hsub]; exact List.mem_cons_self)).1
    have hch_self : ∀ s ∈ fslots, s.child ∈ subIds nodes s.child := fun s hs => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
      exact (hchild i hi (hlen ▸ hi)).self_mem_subIds
    have hch_sub : ∀ s ∈ fslots, s.child ∈ subIds nodes id := fun s hs => by
      rw [hsub]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨s, List.mem_reverse.mpr hs, hch_self s hs⟩)
    have hnd_stack : ∀ (ls : List FlatSlot), (∀ s ∈ ls, s ∈ fslots) →
        (ls.map fun s => subIds nodes s.child).Pairwise List.Disjoint →
        (∀ s ∈ ls, s.child ∉ rest) → (ls.map FlatSlot.child ++ rest).Nodup := by
      intro ls hmem hpw hnotr
      rw [List.nodup_append]
      refine ⟨List.pairwise_map.mpr (List.Pairwise.imp_of_mem (fun {s₁ s₂} hs₁ _ hd heq =>
          hd (hch_self s₁ (hmem s₁ hs₁)) (heq ▸ hch_self s₁ (hmem s₁ hs₁)))
        (List.pairwise_map.mp hpw)), hnd_rest, fun c hc r hr hcr => ?_⟩
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hc
      exact hnotr s hs (hcr ▸ hr)
    have hrev_pw : (fslots.reverse.map fun s => subIds nodes s.child).Pairwise List.Disjoint := by
      rw [List.map_reverse, List.pairwise_reverse]
      exact hdisj_ch.imp fun h => h.symm
    have hfilt : ((fslots.reverse.map FlatSlot.child).filter fun c =>
        decide (c < id) && !(done.contains c)) = fslots.reverse.map FlatSlot.child := by
      rw [List.filter_eq_self]
      intro c hc
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hc
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mp hs)
      simp [(hfields i hi (hlen ▸ hi)).1, (hdisj _ (hch_sub _ (List.getElem_mem hi))).1]
    have hstep1 : flatSubNodesStep nodes (done, id :: rest) =
        (done ++ [id], fslots.reverse.map FlatSlot.child ++ rest) := by
      simp only [flatSubNodesStep, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        List.headD_cons, List.tail_cons, hid, decide_true, hcont, Bool.not_false, Bool.and_true,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hid, Option.getD_some, hnd]
      change (done ++ [id], (((fslots.reverse.map FlatSlot.child).filter fun c =>
          decide (c < id) && !(done.contains c)) ++ rest).dedup) = _
      rw [hfilt, List.dedup_eq_self.mpr (hnd_stack fslots.reverse (fun _ h => List.mem_reverse.mp h)
        hrev_pw fun s hs => (hdisj _ (hch_sub s (List.mem_reverse.mp hs))).2)]
    have hwalk : ∀ (ls : List FlatSlot) (d : List ℕ),
        (∀ s ∈ ls, s ∈ fslots) →
        (ls.map fun s => subIds nodes s.child).Pairwise List.Disjoint →
        (∀ s ∈ ls, ∀ k ∈ subIds nodes s.child, k ∉ d ∧ k ∉ rest) →
        (flatSubNodesStep nodes)^[(ls.flatMap fun s => subIds nodes s.child).length]
          (d, ls.map FlatSlot.child ++ rest) =
          (d ++ ls.flatMap (fun s => subIds nodes s.child), rest) := by
      intro ls
      induction ls with
      | nil => intro d _ _ _; simp
      | cons s ls ih_ls =>
        intro d hmem_ls hpw_ls hdisj_ls
        rw [List.map_cons, List.pairwise_cons] at hpw_ls
        simp only [List.flatMap_cons, List.length_append, List.map_cons, List.cons_append]
        rw [add_comm, Function.iterate_add_apply]
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (hmem_ls s List.mem_cons_self)
        have htail_mem : ∀ t ∈ ls, t ∈ fslots := fun t ht => hmem_ls t (List.mem_cons_of_mem _ ht)
        have hfirst := ih i hi (hlen ▸ hi) d (ls.map FlatSlot.child ++ rest)
          (fun k hk => ⟨(hdisj_ls _ List.mem_cons_self k hk).1, fun hkr =>
            (List.mem_append.mp hkr).elim
              (fun h => let ⟨t, ht, htc⟩ := List.mem_map.mp h
                hpw_ls.1 _ (List.mem_map_of_mem ht) hk (htc ▸ hch_self t (htail_mem t ht)))
              (hdisj_ls _ List.mem_cons_self k hk).2⟩)
          (hnd_stack ls htail_mem hpw_ls.2 fun t ht =>
            (hdisj_ls t (List.mem_cons_of_mem _ ht) _ (hch_self t (htail_mem t ht))).2)
        rw [hfirst]
        simpa only [List.append_assoc] using ih_ls (d ++ subIds nodes (fslots[i]'hi).child)
          htail_mem hpw_ls.2 fun t ht k hk =>
            ⟨fun hkd => (List.mem_append.mp hkd).elim
              (hdisj_ls t (List.mem_cons_of_mem _ ht) k hk).1
              (fun h => hpw_ls.1 _ (List.mem_map_of_mem ht) h hk),
             (hdisj_ls t (List.mem_cons_of_mem _ ht) k hk).2⟩
    rw [hsub, List.length_cons, Function.iterate_succ_apply, hstep1]
    have hw := hwalk fslots.reverse (done ++ [id])
      (fun _ h => List.mem_reverse.mp h) hrev_pw fun s hs k hk => by
        have hmem_k : k ∈ subIds nodes id := by
          rw [hsub]; exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨s, hs, hk⟩)
        refine ⟨fun hkd => (List.mem_append.mp hkd).elim (hdisj k hmem_k).1 fun h => ?_,
          (hdisj k hmem_k).2⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mp hs)
        have := (mem_subIds_le (hchild i hi (hlen ▸ hi)) _ (List.mem_singleton.mp h ▸ hk)).1
        have := (hfields i hi (hlen ▸ hi)).1
        omega
    simpa only [List.append_assoc, List.singleton_append] using hw

theorem flatAllSubNodes_eq_subIds {nodes : List FlatNode} {n id : ℕ} {b : Blossom n}
    (ht : TreeNode nodes n id b) (hb : b.StructValid) :
    flatAllSubNodes nodes n id = subIds nodes id := by
  have hlen : (subIds nodes id).length ≤ 2 * n := by
    rw [ht.length_subIds_eq_treeSize]
    have h1 := treeSize_le_two_mul_card hb
    have h2 : b.verts.card ≤ n := by simpa using Finset.card_le_univ b.verts
    omega
  simp only [flatAllSubNodes, ht.id_lt, ↓reduceIte]
  rw [show 2 * n = (2 * n - (subIds nodes id).length) + (subIds nodes id).length by omega,
    Function.iterate_add_apply,
    ht.flatSubNodesStep_iter_eq [] [] (fun _ _ => ⟨by simp, by simp⟩) List.nodup_nil,
    List.nil_append, flatSubNodesStep_nil]

theorem flatVerts_contains {nodes : List FlatNode} {n id : ℕ} {b : Blossom n}
    (ht : TreeNode nodes n id b) (hb : b.StructValid) (v : ℕ) :
    (flatVerts nodes n id).contains v = decide (∃ hv : v < n, ⟨v, hv⟩ ∈ b.verts) := by
  have hmem : ∀ (nodes : List FlatNode) (n id : ℕ) (b : Blossom n),
      TreeNode nodes n id b → ∀ v : ℕ,
        v ∈ (((subIds nodes id).filter fun k => (nodes.getD k defaultFlatNode).isLeaf).map
          fun k => (nodes.getD k defaultFlatNode).vert) ↔
        ∃ hv : v < n, ⟨v, hv⟩ ∈ b.verts := by
    intro nodes n id b ht
    induction ht with
    | @leaf id v₀ hid hnd =>
      intro x
      rw [subIds_leaf hid hnd]
      simp only [List.filter_cons, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hid,
        Option.getD_some, hnd, ↓reduceIte, List.filter_nil, List.map_cons, List.map_nil,
        List.mem_singleton, Blossom.verts_leaf, Finset.mem_singleton]
      constructor
      · rintro rfl; exact ⟨v₀.isLt, Fin.ext rfl⟩
      · rintro ⟨hv, hfeq⟩; exact congrArg Fin.val hfeq
    | @node id _ head tail fslots hid hnd hlen hfields _ _ ih =>
      intro x
      rw [subIds_eq_of_node hid hnd hlen hfields]
      simp only [List.filter_cons, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hid,
        Option.getD_some, hnd, Bool.false_eq_true, ↓reduceIte, List.filter_flatMap,
        List.map_flatMap, List.mem_flatMap]
      constructor
      · rintro ⟨s, hs, hxs⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mp hs)
        obtain ⟨hx_lt, hxv⟩ := (ih i hi (hlen ▸ hi) x).mp hxs
        exact ⟨hx_lt, Blossom.mem_verts_node_iff.mpr
          ⟨(head :: tail)[i]'(hlen ▸ hi), List.getElem_mem _, hxv⟩⟩
      · rintro ⟨hx_lt, hxv⟩
        obtain ⟨bs, hbs, hxs⟩ := Blossom.mem_verts_node_iff.mp hxv
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hbs
        have hi₁ : i < fslots.length := hlen.symm ▸ hi
        exact ⟨fslots[i]'hi₁, List.mem_reverse.mpr (List.getElem_mem hi₁),
          (ih i hi₁ hi x).mpr ⟨hx_lt, hxs⟩⟩
  rw [flatVerts, ht.flatAllSubNodes_eq_subIds hb, List.contains_eq_mem,
    decide_eq_decide]
  exact hmem nodes n id b ht v

theorem flatVerts_contains_fin {nodes : List FlatNode} {n id : ℕ} {b : Blossom n}
    (ht : TreeNode nodes n id b) (hb : b.StructValid) (v : Fin n) :
    (flatVerts nodes n id).contains v.val = decide (v ∈ b.verts) := by
  rw [ht.flatVerts_contains hb v.val, decide_eq_decide]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨v.isLt, h⟩⟩

private theorem flatOddSlotEdges_cons_cons (f₁ f₂ : FlatSlot) (rest : List FlatSlot) :
    flatOddSlotEdges (f₁ :: f₂ :: rest) =
      (f₁.exitVert, f₁.nextEntry) :: flatOddSlotEdges rest := by
  simp only [flatOddSlotEdges, List.length_cons,
    show (rest.length + 1 + 1) / 2 = rest.length / 2 + 1 by omega,
    List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def, Nat.mul_zero,
    List.getD_cons_zero]
  congr 1

theorem flatOddSlotEdges_eq {n : ℕ} :
    ∀ {fslots : List FlatSlot} {bslots : List (BlossomSlot (Blossom n) n)},
      fslots.length = bslots.length →
      (∀ (i : ℕ) (h₁ : i < fslots.length) (h₂ : i < bslots.length),
        (fslots[i]'h₁).exitVert = (bslots[i]'h₂).edge.exitVert.val ∧
        (fslots[i]'h₁).nextEntry = (bslots[i]'h₂).edge.nextEntry.val) →
      flatOddSlotEdges fslots = (Blossom.oddSlotEdges bslots).map fun e => (e.1.val, e.2.val)
  | [], [], _, _ => rfl
  | [_], [_], _, _ => by simp [flatOddSlotEdges, Blossom.oddSlotEdges]
  | f₁ :: f₂ :: fs, b₁ :: b₂ :: bs, hlen, hm => by
    rw [flatOddSlotEdges_cons_cons, Blossom.oddSlotEdges, List.map_cons]
    have h0 := hm 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero] at h0
    refine congrArg₂ List.cons (by simp [CycleEdge.toPair, h0.1, h0.2]) ?_
    refine flatOddSlotEdges_eq (by simp at hlen; omega) fun i h₁ h₂ => ?_
    have hstep := hm (i + 2) (by simp; omega) (by simp; omega)
    exact hstep
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | [_], _ :: _ :: _, hlen, _ => by simp at hlen
  | _ :: _ :: _, [_], hlen, _ => by simp at hlen

private theorem sum_flatMap_int {α : Type*} (l : List α) (f : α → List ℤ) :
    (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem flatInternalMatching_eq {nodes : List FlatNode} {n id : ℕ} {b : Blossom n}
    (ht : TreeNode nodes n id b) (hb : b.StructValid) :
    flatInternalMatching nodes n id = b.internalMatching.map fun e => (e.1.val, e.2.val) := by
  rw [flatInternalMatching, ht.flatAllSubNodes_eq_subIds hb]
  clear hb
  induction ht with
  | @leaf id _ hid hnd =>
    rw [subIds_leaf hid hnd, Blossom.internalMatching_leaf]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hid, hnd]
  | @node id _ head tail fslots hid hnd hlen hfields _ _ ih =>
    rw [subIds_eq_of_node hid hnd hlen hfields, Blossom.internalMatching_node,
      List.reverse_cons, List.flatMap_append, List.reverse_flatMap, List.reverse_reverse,
      List.map_append, List.map_flatMap]
    congr 1
    · rw [List.flatMap_assoc]
      have hcongr : ∀ (l₁ : List FlatSlot) (l₂ : List (BlossomSlot (Blossom n) n)),
          l₁.length = l₂.length →
          (∀ (i : ℕ) (h₁ : i < l₁.length) (h₂ : i < l₂.length),
            ((subIds nodes (l₁[i]'h₁).child).reverse.flatMap fun k =>
              let nd := nodes.getD k defaultFlatNode
              if nd.isLeaf then [] else flatOddSlotEdges nd.slots.tail) =
            (l₂[i]'h₂).sub.internalMatching.map fun e => (e.1.val, e.2.val)) →
          (l₁.flatMap fun s => (subIds nodes s.child).reverse.flatMap fun k =>
              let nd := nodes.getD k defaultFlatNode
              if nd.isLeaf then [] else flatOddSlotEdges nd.slots.tail) =
          (l₂.flatMap fun s => s.sub.internalMatching.map fun e => (e.1.val, e.2.val)) := by
        intro l₁
        induction l₁ with
        | nil => intro l₂ hl _; cases l₂ with | nil => rfl | cons _ _ => simp at hl
        | cons a l₁ ihl =>
          intro l₂ hl hmatch
          cases l₂ with
          | nil => simp at hl
          | cons b l₂ =>
            simp only [List.flatMap_cons]
            exact congrArg₂ (· ++ ·) (hmatch 0 (by simp) (by simp))
              (ihl l₂ (by simpa using hl) fun i h₁ h₂ =>
                hmatch (i + 1) (by simp; omega) (by simp; omega))
      simpa only [Function.comp_def] using hcongr fslots (head :: tail) hlen ih
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hid, Option.getD_some, hnd,
        Bool.false_eq_true, ↓reduceIte]
      cases hf : fslots with
      | nil => simp [hf] at hlen
      | cons fh ft =>
        simp only [List.tail_cons]
        refine flatOddSlotEdges_eq (by simp [hf] at hlen; omega) fun i h₁ h₂ => ?_
        have h1 := hfields (i + 1) (by simp [hf]; omega) (by simp; omega)
        simp only [hf, List.getElem_cons_succ] at h1
        exact ⟨h1.2.1, h1.2.2⟩

private theorem flatCrossesVerts_eq {nodes : List FlatNode} {n id : ℕ} {b : Blossom n}
    (ht : TreeNode nodes n id b) (hb : b.StructValid) (u v : Fin n) :
    flatCrossesVerts (flatVerts nodes n id) u.val v.val =
      decide (SimpleGraph.crossesCut b.verts s(u, v)) := by
  rw [flatCrossesVerts, ht.flatVerts_contains_fin hb u, ht.flatVerts_contains_fin hb v]
  simp only [SimpleGraph.crossesCut]
  by_cases hu : u ∈ b.verts <;> by_cases hv : v ∈ b.verts <;> simp [hu, hv]

theorem flatOddContrib_eq {nodes : List FlatNode} {n id : ℕ} {b : Blossom n}
    (ht : TreeNode nodes n id b) (hb : b.StructValid) (u v : Fin n) :
    ((flatAllSubNodes nodes n id).flatMap fun k =>
      let nd := nodes.getD k defaultFlatNode
      if !nd.isLeaf && flatCrossesVerts (flatVerts nodes n k) u.val v.val then
        [(nd.weight : ℤ)]
      else []).sum =
    ((b.oddSetEntries.filter fun p => SimpleGraph.crossesCut p.1 s(u, v)).map
      fun p => (p.2 : ℤ)).sum := by
  rw [ht.flatAllSubNodes_eq_subIds hb]
  induction ht with
  | @leaf id _ hid hnd =>
    rw [subIds_leaf hid hnd, Blossom.oddSetEntries_leaf]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hid, hnd]
  | @node id w head tail fslots hid hnd hlen hfields hchild hdisj ih =>
    obtain ⟨_, hsub_val, _, _, _⟩ := (Blossom.structValid_node_iff w head tail).mp hb
    have ht_node : TreeNode nodes n id (.node w head tail) :=
      TreeNode.node hid hnd hlen hfields hchild hdisj
    rw [subIds_eq_of_node hid hnd hlen hfields, Blossom.oddSetEntries_node]
    simp only [List.flatMap_cons, List.sum_append, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hid, Option.getD_some, hnd, Bool.not_false, Bool.true_and,
      ht_node.flatCrossesVerts_eq hb u v, List.filter_cons]
    have htail : (List.flatMap
        (fun k =>
          if (!(nodes[k]?.getD defaultFlatNode).isLeaf &&
              flatCrossesVerts (flatVerts nodes n k) u.val v.val) = true
          then [((nodes[k]?.getD defaultFlatNode).weight : ℤ)] else [])
        (fslots.reverse.flatMap fun s => subIds nodes s.child)).sum =
      ((List.filter (fun p => SimpleGraph.crossesCut p.1 s(u, v))
        (head.sub.oddSetEntries ++ tail.flatMap fun s => s.sub.oddSetEntries)).map
        fun p => (p.2 : ℤ)).sum := by
      have h1 : (head.sub.oddSetEntries ++ tail.flatMap fun s => s.sub.oddSetEntries) =
          (head :: tail).flatMap fun s => s.sub.oddSetEntries := rfl
      rw [h1, List.flatMap_assoc, sum_flatMap_int, List.map_reverse, List.sum_reverse,
        List.filter_flatMap, List.map_flatMap, sum_flatMap_int]
      congr 1
      apply List.ext_getElem (by simp [hlen])
      intro i hi _
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      simpa only [List.getD_eq_getElem?_getD] using
        ih i hi (hlen ▸ hi) (hsub_val _ (List.getElem_mem (hlen ▸ hi)))
    by_cases hcr : SimpleGraph.crossesCut (Blossom.node w head tail).verts s(u, v) = true
    · simp only [hcr, decide_true, ↓reduceIte, List.sum_cons, List.sum_nil, add_zero,
        List.map_cons, htail]
    · simp only [hcr, decide_false, Bool.false_eq_true, ↓reduceIte, List.sum_nil, zero_add, htail]

end TreeNode

/-! ### `RepState` representation invariant and query simulation -/

/-- Encode `BlossomLabel` into `ℕ` matching `BlossomFlat` (`0 = outer`, `1 = inner`, `2 = free`). -/
@[expose] def encodeLabel : BlossomLabel → ℕ
  | .outer => 0
  | .inner => 1
  | .free => 2

/-- Entry-level correspondence between a mathematical `ForestEntry` and a flat `FlatEntry`. -/
@[expose] def RepEntry (nodes : List FlatNode) (n : ℕ) (fe : ForestEntry n)
    (ffe : FlatEntry) : Prop :=
  TreeNode nodes n ffe.nodeId fe.blossom ∧
  ffe.label = encodeLabel fe.label ∧
  ffe.parentEdge = fe.parentEdge.map fun e => (e.1.val, e.2.val)

/-- Full state correspondence linking `FlatPhaseState` to `PhaseState D.length`, together with
arena disjointness and value bounds needed for polynomial encoded size. -/
structure RepState (D : List (List ℕ)) (st : PhaseState D.length)
    (fst : FlatPhaseState) : Prop where
  /-- Length of the vertex potential array equals `n = D.length`. -/
  vertexPot_len : fst.vertexPot.length = D.length
  /-- Vertex potentials agree at every vertex `v : Fin D.length`. -/
  vertexPot_eq : ∀ v : Fin D.length, fst.vertexPot.getD v.val 0 = st.vertexPot v
  /-- Entry lists have equal length. -/
  entries_len : fst.entries.length = st.entries.length
  /-- Entries correspond position-by-position. -/
  entries_rep : ∀ (i : ℕ) (h₁ : i < st.entries.length) (h₂ : i < fst.entries.length),
    RepEntry fst.nodes D.length (st.entries[i]'h₁) (fst.entries[i]'h₂)
  /-- Top-level blossoms occupy pairwise disjoint node-ID subtrees in `fst.nodes`. -/
  entries_disj : (fst.entries.map fun fe => subIds fst.nodes fe.nodeId).Pairwise List.Disjoint
  /-- External matching lists match exactly after projecting `Fin` to `ℕ`. -/
  extMatch_eq : fst.extMatch = st.extMatch.map fun e => (e.1.val, e.2.val)
  /-- Value bounds on every node stored in the arena (including dead nodes). -/
  nodes_bounds : ∀ nd ∈ fst.nodes,
    nd.vert ≤ D.length ∧
    nd.weight ≤ 2 * Turing.MultiTapeTM.listMax (Turing.MultiTapeTM.listMax id) D ∧
    nd.slots.length ≤ D.length ∧
    (∀ s ∈ nd.slots, s.child < fst.nodes.length ∧ s.exitVert < D.length ∧ s.nextEntry < D.length)

theorem repState_initState (D : List (List ℕ)) :
    RepState D (PhaseState.initState D.length) (flatInitState D.length) := by
  set n := D.length
  refine ⟨by simp [flatInitState], fun v => by simp [flatInitState, PhaseState.initState],
    by simp [flatInitState, PhaseState.initState], ?_, ?_,
    by simp [flatInitState, PhaseState.initState], ?_⟩
  · intro i h₁ h₂
    simp only [PhaseState.initState, List.length_map, List.length_finRange] at h₁
    simp only [flatInitState, PhaseState.initState, List.getElem_map, List.getElem_finRange,
      List.getElem_range]
    refine ⟨TreeNode.leaf (by simp [h₁]) (by simp), rfl, rfl⟩
  · simp only [flatInitState, List.map_map, Function.comp_def]
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
    intro a b ha hb hlt
    rw [List.mem_range] at ha hb
    rw [TreeNode.subIds_leaf (v := a) (by simp [ha]) (by simp),
      TreeNode.subIds_leaf (v := b) (by simp [hb]) (by simp)]
    simp [Nat.ne_of_gt hlt]
  · intro nd hnd
    simp only [flatInitState, List.mem_map, List.mem_range] at hnd
    obtain ⟨v, hv, rfl⟩ := hnd
    exact ⟨Nat.le_of_lt hv, Nat.zero_le _, Nat.zero_le _, fun _ h => by cases h⟩

theorem flatFullMatching_eq {D : List (List ℕ)} {st : PhaseState D.length} {fst : FlatPhaseState}
    (hrep : RepState D st fst) (hv : st.Valid (symmCost (finDist D))) :
    flatFullMatching D.length fst = st.fullMatching.map fun e => (e.1.val, e.2.val) := by
  rw [flatFullMatching, PhaseState.fullMatching, List.map_append, hrep.extMatch_eq,
    List.map_flatMap]
  congr 1
  have hcongr : ∀ (l₁ : List FlatEntry) (l₂ : List (ForestEntry D.length)),
      l₁.length = l₂.length →
      (∀ (i : ℕ) (h₁ : i < l₁.length) (h₂ : i < l₂.length),
        flatInternalMatching fst.nodes D.length (l₁[i]'h₁).nodeId =
          (l₂[i]'h₂).blossom.internalMatching.map fun e => (e.1.val, e.2.val)) →
      (l₁.flatMap fun fe => flatInternalMatching fst.nodes D.length fe.nodeId) =
      (l₂.flatMap fun fe => fe.blossom.internalMatching.map fun e => (e.1.val, e.2.val)) := by
    intro l₁
    induction l₁ with
    | nil => intro l₂ hl _; cases l₂ with | nil => rfl | cons _ _ => simp at hl
    | cons a l₁ ih =>
      intro l₂ hl hm
      cases l₂ with
      | nil => simp at hl
      | cons b l₂ =>
        simp only [List.flatMap_cons]
        exact congrArg₂ (· ++ ·) (hm 0 (by simp) (by simp))
          (ih l₂ (by simpa using hl) fun i h₁ h₂ => hm (i + 1) (by simp; omega) (by simp; omega))
  exact hcongr fst.entries st.entries hrep.entries_len fun i h₁ h₂ =>
    (hrep.entries_rep i h₂ h₁).1.flatInternalMatching_eq
      (hv.entry_structValid (List.getElem_mem h₂))

theorem flatRawEdgeDual_eq {D : List (List ℕ)} {st : PhaseState D.length} {fst : FlatPhaseState}
    (hrep : RepState D st fst) (hv : st.Valid (symmCost (finDist D))) (u v : Fin D.length) :
    flatRawEdgeDual D.length fst u.val v.val = st.rawEdgeDual (u, v) := by
  simp only [flatRawEdgeDual, PhaseState.rawEdgeDual, hrep.vertexPot_eq u, hrep.vertexPot_eq v]
  congr 1
  rw [List.filter_flatMap, List.map_flatMap, TreeNode.sum_flatMap_int, TreeNode.sum_flatMap_int]
  congr 1
  apply List.ext_getElem (by simp [hrep.entries_len])
  intro i hi _
  simp only [List.length_map] at hi
  simp only [List.getElem_map]
  have hi' : i < st.entries.length := hrep.entries_len ▸ hi
  exact (hrep.entries_rep i hi' hi).1.flatOddContrib_eq
    (hv.entry_structValid (List.getElem_mem hi')) u v

theorem flatFindExpandIdx_eq {D : List (List ℕ)} {st : PhaseState D.length} {fst : FlatPhaseState}
    (hrep : RepState D st fst) :
    flatFindExpandIdx fst = st.findExpandIdx := by
  rw [flatFindExpandIdx, PhaseState.findExpandIdx]
  have hfind : ∀ (k : ℕ) (l₁ : List FlatEntry) (l₂ : List (ForestEntry D.length)),
      l₁.length = l₂.length →
      (∀ (i : ℕ) (h₁ : i < l₁.length) (h₂ : i < l₂.length),
        RepEntry fst.nodes D.length (l₂[i]'h₂) (l₁[i]'h₁)) →
      ((l₁.zipIdx k).find? fun p =>
          let nd := fst.nodes.getD p.1.nodeId defaultFlatNode
          p.1.label == 1 && !nd.isLeaf && nd.weight == 0).map Prod.snd =
      (l₂.findIdx? PhaseState.isZeroInnerBlossom).map (· + k) := by
    intro k l₁
    induction l₁ generalizing k with
    | nil =>
      intro l₂ hl _
      cases l₂ with
      | nil => rfl
      | cons _ _ => simp at hl
    | cons ffe l₁ ih =>
      intro l₂ hl hr
      cases l₂ with
      | nil => simp at hl
      | cons fe l₂ =>
        simp only [List.zipIdx_cons, List.find?_cons, List.findIdx?_cons]
        obtain ⟨ht, hlbl, _⟩ := hr 0 (by simp) (by simp)
        simp only [List.getElem_cons_zero] at ht hlbl
        have hpred : (let nd := fst.nodes.getD ffe.nodeId defaultFlatNode
            ffe.label == 1 && !nd.isLeaf && nd.weight == 0) =
            PhaseState.isZeroInnerBlossom fe := by
          rcases fe with ⟨b, lbl, par⟩
          dsimp only at ht hlbl ⊢
          cases ht with
          | leaf hid hnd =>
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hid, hnd,
              PhaseState.isZeroInnerBlossom]
          | @node _ w _ _ _ hid hnd _ _ _ _ =>
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hid, Option.getD_some,
              hnd, Bool.not_false, Bool.and_true, hlbl, PhaseState.isZeroInnerBlossom]
            cases lbl with
            | outer => simp [encodeLabel]
            | free => simp [encodeLabel]
            | inner =>
              cases w <;> simp [encodeLabel]
        rw [hpred]
        cases PhaseState.isZeroInnerBlossom fe
        · simp only [Bool.false_eq_true, ↓reduceIte, Option.map_map]
          rw [ih (k + 1) l₂ (by simpa using hl) fun i h₁ h₂ =>
            hr (i + 1) (by simp; omega) (by simp; omega)]
          cases l₂.findIdx? PhaseState.isZeroInnerBlossom with
          | none => rfl
          | some j =>
            simp only [Option.map_some, Function.comp_def]
            congr 1
            omega
        · simp
  simpa using hfind 0 fst.entries st.entries hrep.entries_len fun i h₁ h₂ =>
    hrep.entries_rep i h₂ h₁

private theorem range_eq_map_val_finRange (n : ℕ) :
    List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp

private theorem filter_range_eq_map_val {n : ℕ} (p : ℕ → Bool) (q : Fin n → Bool)
    (hpq : ∀ v : Fin n, p v.val = q v) :
    (List.range n).filter p = ((List.finRange n).filter q).map Fin.val := by
  rw [range_eq_map_val_finRange, List.filter_map]
  congr 1
  exact List.filter_congr fun v _ => hpq v

private theorem zipIdx_flatMap_eq {α β γ : Type*} (l₁ : List α) (l₂ : List β)
    (f₁ : α × ℕ → List γ) (f₂ : β × ℕ → List γ) (hlen : l₁.length = l₂.length)
    (heq : ∀ (i : ℕ) (h₁ : i < l₁.length) (h₂ : i < l₂.length),
      f₁ (l₁[i]'h₁, i) = f₂ (l₂[i]'h₂, i)) :
    l₁.zipIdx.flatMap f₁ = l₂.zipIdx.flatMap f₂ := by
  have haux : ∀ (k : ℕ) (a : List α) (b : List β), a.length = b.length →
      (∀ (i : ℕ) (h₁ : i < a.length) (h₂ : i < b.length),
        f₁ (a[i]'h₁, k + i) = f₂ (b[i]'h₂, k + i)) →
      (a.zipIdx k).flatMap f₁ = (b.zipIdx k).flatMap f₂ := by
    intro k a
    induction a generalizing k with
    | nil => intro b hl _; cases b with | nil => rfl | cons _ _ => simp at hl
    | cons x a ih =>
      intro b hl hm
      cases b with
      | nil => simp at hl
      | cons y b =>
        simp only [List.zipIdx_cons, List.flatMap_cons]
        have h0 := hm 0 (by simp) (by simp)
        simp only [List.getElem_cons_zero, Nat.add_zero] at h0
        refine congrArg₂ (· ++ ·) h0 (ih (k + 1) b (by simpa using hl) fun i h₁ h₂ => ?_)
        have hi := hm (i + 1) (by simp; omega) (by simp; omega)
        simpa only [List.getElem_cons_succ, show k + (i + 1) = k + 1 + i by omega] using hi
  exact haux 0 l₁ l₂ hlen fun i h₁ h₂ => by simpa using heq i h₁ h₂

theorem flatOuterOuterCandidates_eq {D : List (List ℕ)} {st : PhaseState D.length}
    {fst : FlatPhaseState} (hrep : RepState D st fst) (hv : st.Valid (symmCost (finDist D))) :
    flatOuterOuterCandidates D.length fst =
      st.outerOuterCandidates.map fun c => ⟨c.i₁, c.i₂, c.u.val, c.v.val⟩ := by
  rw [flatOuterOuterCandidates, PhaseState.outerOuterCandidates, List.map_flatMap]
  refine zipIdx_flatMap_eq fst.entries st.entries _ _ hrep.entries_len fun i₁ h₁ h₁' => ?_
  obtain ⟨ht₁, hlbl₁, _⟩ := hrep.entries_rep i₁ h₁' h₁
  have ho₁ : (fst.entries[i₁].label == 0) = (st.entries[i₁].label == .outer) := by
    rw [hlbl₁]; cases st.entries[i₁].label <;> rfl
  rw [ho₁]
  cases st.entries[i₁].label == .outer
  · simp
  · simp only [↓reduceIte, List.map_flatMap]
    refine zipIdx_flatMap_eq fst.entries st.entries _ _ hrep.entries_len fun i₂ h₂ h₂' => ?_
    obtain ⟨ht₂, hlbl₂, _⟩ := hrep.entries_rep i₂ h₂' h₂
    have ho₂ : (fst.entries[i₂].label == 0) = (st.entries[i₂].label == .outer) := by
      rw [hlbl₂]; cases st.entries[i₂].label <;> rfl
    rw [ho₂]
    cases (st.entries[i₂].label == .outer && i₁ != i₂)
    · simp
    · simp only [↓reduceIte, List.map_flatMap, List.map_map, Function.comp_def]
      rw [filter_range_eq_map_val _ _ (ht₁.flatVerts_contains_fin
          (hv.entry_structValid (List.getElem_mem h₁'))),
        filter_range_eq_map_val _ _ (ht₂.flatVerts_contains_fin
          (hv.entry_structValid (List.getElem_mem h₂')))]
      simp [List.flatMap_map, List.map_map, Function.comp_def]

theorem flatFindTightOuterOuter_eq {D : List (List ℕ)} {st : PhaseState D.length}
    {fst : FlatPhaseState} (hrep : RepState D st fst) (hv : st.Valid (symmCost (finDist D))) :
    flatFindTightOuterOuter D fst =
      (st.findTightOuterOuter (symmCost (finDist D))).map
        fun c => ⟨c.i₁, c.i₂, c.u.val, c.v.val⟩ := by
  rw [flatFindTightOuterOuter, PhaseState.findTightOuterOuter,
    flatOuterOuterCandidates_eq hrep hv, List.find?_map]
  congr 2
  funext c
  simp only [Function.comp_def, flatRawEdgeDual_eq hrep hv c.u c.v,
    flatSymmDist_eq_symmCost D c.u c.v]

private theorem findMatchedPartner_map_val {n : ℕ} (M : List (Fin n × Fin n)) (v : Fin n) :
    findMatchedPartner (M.map fun e => (e.1.val, e.2.val)) v.val =
      (findMatchedPartner M v).map Fin.val := by
  induction M with
  | nil => rfl
  | cons e M ih =>
    simp only [findMatchedPartner, List.map_cons, List.findSome?_cons] at ih ⊢
    by_cases ha : e.1 = v
    · simp [ha]
    · have ha' : e.1.val ≠ v.val := fun h => ha (Fin.ext h)
      by_cases hb : e.2 = v
      · simp [ha, ha', hb]
      · have hb' : e.2.val ≠ v.val := fun h => hb (Fin.ext h)
        simp [ha, ha', hb, hb', ih]

/-- Correspondence between a mathematical outer–free candidate and a flat `OuterFreeCand`. -/
@[expose] def RepOuterFreeCand {n : ℕ} (st : PhaseState n) (fst : FlatPhaseState)
    (c : PhaseState.OuterFreeCandidate n) (fc : OuterFreeCand) : Prop :=
  fc.u = c.u.val ∧ fc.v = c.v.val ∧
  (∃ (iy : ℕ) (h₁ : iy < st.entries.length) (h₂ : iy < fst.entries.length),
    st.entries[iy]'h₁ = c.y ∧ fst.entries[iy]'h₂ = fc.y) ∧
  (∃ (iz : ℕ) (h₁ : iz < st.entries.length) (h₂ : iz < fst.entries.length),
    st.entries[iz]'h₁ = c.z ∧ fst.entries[iz]'h₂ = fc.z)

private theorem find?_forall₂ {α β : Type*} {R : α → β → Prop} (p₁ : α → Bool) (p₂ : β → Bool)
    {l₁ : List α} {l₂ : List β} (h : List.Forall₂ R l₁ l₂) (hp : ∀ a b, R a b → p₁ a = p₂ b) :
    Option.Rel R (l₁.find? p₁) (l₂.find? p₂) := by
  induction h with
  | nil => exact .none
  | cons hr _ ih =>
    simp only [List.find?_cons, hp _ _ hr]
    cases p₂ _
    · exact ih
    · exact .some hr

private theorem map_eq_of_forall₂ {α β γ : Type*} {R : α → β → Prop} {g₁ : α → γ} {g₂ : β → γ}
    {l₁ : List α} {l₂ : List β} (h : List.Forall₂ R l₁ l₂) (hg : ∀ a b, R a b → g₁ a = g₂ b) :
    l₁.map g₁ = l₂.map g₂ := by
  induction h with
  | nil => rfl
  | cons hr _ ih => exact congrArg₂ List.cons (hg _ _ hr) ih

private theorem entries_forall₂ {D : List (List ℕ)} {st : PhaseState D.length}
    {fst : FlatPhaseState} (hrep : RepState D st fst) :
    List.Forall₂ (fun fe ffe =>
      ∃ (i : ℕ) (h₁ : i < st.entries.length) (h₂ : i < fst.entries.length),
        st.entries[i]'h₁ = fe ∧ fst.entries[i]'h₂ = ffe)
      st.entries fst.entries :=
  List.forall₂_of_length_eq_of_get hrep.entries_len.symm fun i h₁ h₂ =>
    ⟨i, h₁, h₂, rfl, rfl⟩

theorem flatOuterFreeCandidates_forall₂ {D : List (List ℕ)} {st : PhaseState D.length}
    {fst : FlatPhaseState} (hrep : RepState D st fst) (hv : st.Valid (symmCost (finDist D))) :
    List.Forall₂ (RepOuterFreeCand st fst)
      st.outerFreeCandidates (flatOuterFreeCandidates D.length fst) := by
  rw [PhaseState.outerFreeCandidates, flatOuterFreeCandidates]
  refine List.rel_flatMap (entries_forall₂ hrep) fun x fx ⟨ix, hx₁, hx₂, hxeq, hfxeq⟩ => ?_
  obtain ⟨htx, hlblx, _⟩ := hxeq ▸ hfxeq ▸ hrep.entries_rep ix hx₁ hx₂
  have hx_mem : x ∈ st.entries := hxeq ▸ List.getElem_mem hx₁
  have hox : (x.label == .outer) = (fx.label == 0) := by
    rw [hlblx]; cases x.label <;> rfl
  rw [← hox]
  cases x.label == .outer
  · exact .nil
  · simp only [↓reduceIte]
    refine List.rel_flatMap (entries_forall₂ hrep) fun y fy ⟨iy, hy₁, hy₂, hyeq, hfyeq⟩ => ?_
    obtain ⟨hty, hlbly, _⟩ := hyeq ▸ hfyeq ▸ hrep.entries_rep iy hy₁ hy₂
    have hy_mem : y ∈ st.entries := hyeq ▸ List.getElem_mem hy₁
    have hfy : (y.label == .free) = (fy.label == 2) := by
      rw [hlbly]; cases y.label <;> rfl
    rw [← hfy]
    cases y.label == .free
    · exact .nil
    · simp only [↓reduceIte]
      have hy_val : y.blossom.StructValid := hv.entry_structValid hy_mem
      have hx_val : x.blossom.StructValid := hv.entry_structValid hx_mem
      rw [hrep.extMatch_eq, hty.flatBase_eq_base hy_val,
        findMatchedPartner_map_val st.extMatch y.blossom.base]
      cases findMatchedPartner st.extMatch y.blossom.base with
      | none => exact .nil
      | some zb =>
        simp only [Option.map_some, Option.elim_some]
        have hfind := find?_forall₂
          (fun z : ForestEntry D.length => z.blossom.base == zb)
          (fun fz : FlatEntry => flatBase fst.nodes D.length fz.nodeId == zb.val)
          (entries_forall₂ hrep)
          fun z fz ⟨iz, hz₁, hz₂, hzeq, hfzeq⟩ => by
            have htz := (hzeq ▸ hfzeq ▸ hrep.entries_rep iz hz₁ hz₂).1
            rw [htz.flatBase_eq_base (hv.entry_structValid (hzeq ▸ List.getElem_mem hz₁))]
            simp [Fin.ext_iff]
        cases h1 : st.entries.find? (fun z => z.blossom.base == zb) <;>
          cases h2 : fst.entries.find? (fun fz => flatBase fst.nodes D.length fz.nodeId == zb.val)
        · exact .nil
        · rw [h1, h2] at hfind; cases hfind
        · rw [h1, h2] at hfind; cases hfind
        · rw [h1, h2] at hfind
          cases hfind with
          | some hfz =>
            simp only [Option.elim_some]
            rw [filter_range_eq_map_val _ _ (htx.flatVerts_contains_fin hx_val),
              filter_range_eq_map_val _ _ (hty.flatVerts_contains_fin hy_val),
              List.flatMap_map]
            refine List.rel_flatMap (List.forall₂_same.mpr fun _ _ => rfl) fun u u' hu => ?_
            subst hu
            rw [List.map_map]
            refine List.forall₂_of_length_eq_of_get (by simp) fun i hi₁ hi₂ => ?_
            simp only [List.get_eq_getElem, List.getElem_map, Function.comp_def]
            exact ⟨rfl, rfl, ⟨iy, hy₁, hy₂, hyeq, hfyeq⟩, hfz⟩

theorem flatFindTightOuterFree_spec {D : List (List ℕ)} {st : PhaseState D.length}
    {fst : FlatPhaseState} (hrep : RepState D st fst) (hv : st.Valid (symmCost (finDist D))) :
    Option.Rel (RepOuterFreeCand st fst)
      (st.findTightOuterFree (symmCost (finDist D))) (flatFindTightOuterFree D fst) := by
  rw [PhaseState.findTightOuterFree, flatFindTightOuterFree]
  refine find?_forall₂ _ _ (flatOuterFreeCandidates_forall₂ hrep hv) fun c fc ⟨hu, hv', _, _⟩ => ?_
  rw [hu, hv', flatRawEdgeDual_eq hrep hv c.u c.v, flatSymmDist_eq_symmCost D c.u c.v]

private theorem halfSlack_eq_of_mem_outerOuter {D : List (List ℕ)} {st : PhaseState D.length}
    (hv : st.Valid (symmCost (finDist D))) {c : PhaseState.OuterOuterCandidate D.length}
    (hc : c ∈ st.outerOuterCandidates) :
    flatHalfSlack (symmCost (finDist D) c.u c.v) (st.rawEdgeDual (c.u, c.v)) =
      ((2 * (symmCost (finDist D) c.u c.v : ℤ) - st.rawEdgeDual (c.u, c.v)) / 2).toNat := by
  obtain ⟨hi₁, hi₂, _, _, hne, hu_mem, hv_mem⟩ :=
    (PhaseState.mem_outerOuterCandidates_iff st c).mp hc
  have huv : c.u ≠ c.v := fun heq => hne (hv.unique_entry_idx hi₁ hi₂ hu_mem (heq ▸ hv_mem))
  have hfeas : st.rawEdgeDual (c.u, c.v) ≤ 2 * (symmCost (finDist D) c.u c.v : ℤ) := by
    rw [st.rawEdgeDual_eq_edgeDual hv.isPart]
    exact hv.feasible c.u c.v huv
  simp only [flatHalfSlack]
  omega

theorem flatComputeDualDelta_eq {D : List (List ℕ)} {st : PhaseState D.length}
    {fst : FlatPhaseState} (hrep : RepState D st fst) (hv : st.Valid (symmCost (finDist D))) :
    flatComputeDualDelta D fst = st.computeDualDelta (symmCost (finDist D)) := by
  rw [flatComputeDualDelta, PhaseState.computeDualDelta]
  congr 2
  simp only [flatDualDeltaCandidates, PhaseState.dualDeltaCandidates]
  have h1 : (fst.entries.flatMap fun fe =>
      let nd := fst.nodes.getD fe.nodeId defaultFlatNode
      if fe.label == 1 && !nd.isLeaf then [nd.weight] else []) =
      (st.entries.filterMap fun fe =>
        match fe.label, fe.blossom with
        | .inner, .node w _ _ => some w
        | _, _ => none) := by
    have haux : ∀ (l₁ : List (ForestEntry D.length)) (l₂ : List FlatEntry),
        List.Forall₂ (RepEntry fst.nodes D.length) l₁ l₂ →
        (l₂.flatMap fun fe =>
          let nd := fst.nodes.getD fe.nodeId defaultFlatNode
          if fe.label == 1 && !nd.isLeaf then [nd.weight] else []) =
        (l₁.filterMap fun fe =>
          match fe.label, fe.blossom with
          | .inner, .node w _ _ => some w
          | _, _ => none) := by
      intro l₁ l₂ h
      induction h with
      | nil => rfl
      | @cons fe ffe _ _ hr _ ih =>
        obtain ⟨ht, hlbl, _⟩ := hr
        rcases fe with ⟨b, lbl, par⟩
        dsimp only at ht hlbl
        simp only [List.flatMap_cons, List.filterMap_cons]
        cases ht with
        | @leaf _ v₀ hid hnd =>
          have hget : fst.nodes.getD ffe.nodeId defaultFlatNode = ⟨true, v₀.val, 0, []⟩ := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hid, hnd]; rfl
          simp only [hget, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
            List.nil_append]
          exact ih
        | @node _ w _ _ fslots hid hnd _ _ _ _ =>
          have hget : fst.nodes.getD ffe.nodeId defaultFlatNode = ⟨false, 0, w, fslots⟩ := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hid, hnd]; rfl
          simp only [hget, Bool.not_false, Bool.and_true, hlbl]
          cases lbl
          · simp only [encodeLabel, show (0 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte,
              List.nil_append]
            exact ih
          · simp only [encodeLabel, beq_self_eq_true, ↓reduceIte, List.singleton_append]
            exact congrArg (w :: ·) ih
          · simp only [encodeLabel, show (2 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte,
              List.nil_append]
            exact ih
    exact haux st.entries fst.entries
      ((entries_forall₂ hrep).imp fun _ _ ⟨i, h₁, h₂, heq1, heq2⟩ =>
        heq1 ▸ heq2 ▸ hrep.entries_rep i h₁ h₂)
  have h2 : ((flatOuterFreeCandidates D.length fst).map fun c =>
      (2 * (flatSymmDist D c.u c.v : ℤ) - flatRawEdgeDual D.length fst c.u c.v).toNat) =
      (st.outerFreeCandidates.map fun c =>
        (2 * (symmCost (finDist D) c.u c.v : ℤ) - st.rawEdgeDual (c.u, c.v)).toNat) := by
    refine (map_eq_of_forall₂ (flatOuterFreeCandidates_forall₂ hrep hv)
      fun c fc ⟨hu, hv', _, _⟩ => ?_).symm
    rw [hu, hv', flatSymmDist_eq_symmCost D c.u c.v, flatRawEdgeDual_eq hrep hv c.u c.v]
  have h3 : ((flatOuterOuterCandidates D.length fst).map fun c =>
      flatHalfSlack (flatSymmDist D c.u c.v) (flatRawEdgeDual D.length fst c.u c.v)) =
      (st.outerOuterCandidates.map fun c =>
        ((2 * (symmCost (finDist D) c.u c.v : ℤ) - st.rawEdgeDual (c.u, c.v)) / 2).toNat) := by
    rw [flatOuterOuterCandidates_eq hrep hv, List.map_map]
    refine List.map_congr_left fun c hc => ?_
    simp only [Function.comp_def, flatSymmDist_eq_symmCost D c.u c.v,
      flatRawEdgeDual_eq hrep hv c.u c.v]
    exact halfSlack_eq_of_mem_outerOuter hv hc
  rw [h1, h2, h3]
  congr 3
  funext fe
  cases fe.label <;> cases fe.blossom <;> rfl

/-! ### Path, prefix-splitting, and matching-edge-removal simulation -/

private theorem find?_zipIdx_take_unique {D : List (List ℕ)} {st : PhaseState D.length}
    {fst : FlatPhaseState} (hrep : RepState D st fst) (hv : st.Valid (symmCost (finDist D)))
    {i j : ℕ} (hi : i < st.entries.length) (hj : j < i) {u : Fin D.length}
    (hu : u ∈ (st.entries[j]'(by omega)).blossom.verts) :
    ((fst.entries.take i).zipIdx.find? fun p =>
      (flatVerts fst.nodes D.length p.1.nodeId).contains u.val) =
      some (fst.entries[j]'(by rw [hrep.entries_len]; omega), j) := by
  have hj' : j < fst.entries.length := by rw [hrep.entries_len]; omega
  have hlen_t : (fst.entries.take i).length = i := by
    rw [List.length_take, Nat.min_eq_left (by rw [hrep.entries_len]; omega)]
  have hmem : (fst.entries[j]'hj', j) ∈ (fst.entries.take i).zipIdx := by
    rw [List.mem_iff_getElem]
    refine ⟨j, by rw [List.length_zipIdx, hlen_t]; exact hj, ?_⟩
    simp [List.getElem_zipIdx, List.getElem_take]
  have hpred_j :
      (flatVerts fst.nodes D.length (fst.entries[j]'hj').nodeId).contains u.val = true := by
    rw [(hrep.entries_rep j (by omega) hj').1.flatVerts_contains_fin
      (hv.entry_structValid (List.getElem_mem (by omega)))]
    exact decide_eq_true hu
  cases hf : (fst.entries.take i).zipIdx.find? fun p =>
      (flatVerts fst.nodes D.length p.1.nodeId).contains u.val with
  | none =>
    exact absurd hpred_j (by simpa using List.find?_eq_none.mp hf _ hmem)
  | some p =>
    have hp_mem := List.mem_of_find?_eq_some hf
    have hp_pred := List.find?_some hf
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hp_mem
    simp only [List.length_zipIdx, hlen_t] at hk
    simp only [List.getElem_zipIdx, Nat.zero_add, List.getElem_take] at hget
    have hk_st : k < st.entries.length := by omega
    have hk_f : k < fst.entries.length := by rw [hrep.entries_len]; omega
    have hu_k : u ∈ (st.entries[k]'hk_st).blossom.verts := by
      have hp1 : p.1 = fst.entries[k]'hk_f := (congrArg Prod.fst hget).symm
      rw [hp1, (hrep.entries_rep k hk_st hk_f).1.flatVerts_contains_fin
        (hv.entry_structValid (List.getElem_mem hk_st))] at hp_pred
      exact of_decide_eq_true hp_pred
    have hkj : k = j := hv.unique_entry_idx hk_st (by omega) hu_k hu
    subst hkj
    exact congrArg some hget.symm

private theorem flatAncestorsStep_iter_eq {D : List (List ℕ)} {st : PhaseState D.length}
    {fst : FlatPhaseState} (hrep : RepState D st fst) (hv : st.Valid (symmCost (finDist D))) :
    ∀ (i : ℕ) (hi : i < st.entries.length), st.entries[i].label ≠ .free →
      ∀ (tail : List ℕ) (k : ℕ), i ≤ k →
        (flatAncestorsStep fst.nodes fst.entries D.length)^[k] (i :: tail) =
          PhaseState.rootPath st.entries i ++ tail
  | i, hi, hnf, tail, k, hk => by
    have hi_f : i < fst.entries.length := hrep.entries_len.symm ▸ hi
    obtain ⟨_, _, hpar_eq⟩ := hrep.entries_rep i hi hi_f
    have hget_f : fst.entries.getD i defaultFlatEntry = fst.entries[i]'hi_f := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_f]
    cases hpar : st.entries[i].parentEdge with
    | none =>
      have hrp : PhaseState.rootPath st.entries i = [i] :=
        PhaseState.rootPath_eq_singleton_of_none hi hpar
      have hfix : flatAncestorsStep fst.nodes fst.entries D.length (i :: tail) = i :: tail := by
        simp only [flatAncestorsStep, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          List.headD_cons, hget_f, hpar_eq, hpar, Option.map_none, Option.elim_none]
      have hiter :
          (flatAncestorsStep fst.nodes fst.entries D.length)^[k] (i :: tail) = i :: tail := by
        clear hk
        induction k with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', ih, hfix]
      rw [hrp, hiter, List.singleton_append]
    | some e =>
      rcases e with ⟨pu, pv⟩
      have hparent : ∃ (j : ℕ) (hj : j < i),
          st.entries[j].label ≠ .free ∧ pu ∈ (st.entries[j]'(by omega)).blossom.verts := by
        cases hlbl : st.entries[i].label with
        | free => exact absurd hlbl hnf
        | outer =>
          obtain ⟨j, hj, hj_in, hp_eq, _⟩ := hv.outerChildSpec i hi hlbl (pu, pv) hpar
          have hpu : pu = (st.entries[j]'(by omega)).blossom.base := (Prod.mk.inj hp_eq).1
          refine ⟨j, hj, by simp [hj_in], ?_⟩
          rw [hpu]
          exact Blossom.base_mem_verts _
        | inner =>
          obtain ⟨⟨p, hpar', j, hj, hj_out, hp1, _, _⟩, _⟩ := hv.innerSpec i hi hlbl
          have hpeq : p = (pu, pv) := Option.some.inj (hpar'.symm.trans hpar)
          rw [hpeq] at hp1
          exact ⟨j, hj, by simp [hj_out], hp1⟩
      obtain ⟨j, hj, hj_nf, hpu_j⟩ := hparent
      have hj_st : j < st.entries.length := by omega
      cases k with
      | zero => omega
      | succ k =>
        have hstep :
            flatAncestorsStep fst.nodes fst.entries D.length (i :: tail) =
              j :: i :: tail := by
          simp only [flatAncestorsStep, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
            List.headD_cons, hget_f, hpar_eq, hpar, Option.map_some, Option.elim_some,
            find?_zipIdx_take_unique hrep hv hi hj hpu_j, hj]
        rw [Function.iterate_succ_apply, hstep]
        have ih := flatAncestorsStep_iter_eq hrep hv j hj_st hj_nf (i :: tail) k (by omega)
        have hrp := PhaseState.rootPath_eq_append_singleton_of_parent hv hi hj hpar hpu_j
        rw [ih, hrp, List.append_assoc, List.singleton_append]
termination_by i => i

theorem flatRootPath_eq {D : List (List ℕ)} {st : PhaseState D.length} {fst : FlatPhaseState}
    (hrep : RepState D st fst) (hv : st.Valid (symmCost (finDist D)))
    {i : ℕ} (hi : i < st.entries.length) (hnf : st.entries[i].label ≠ .free) :
    flatRootPath fst.nodes fst.entries D.length i = PhaseState.rootPath st.entries i := by
  have hlen : i ≤ fst.entries.length := by
    have := hrep.entries_len
    omega
  simpa only [flatRootPath, List.append_nil] using
    flatAncestorsStep_iter_eq hrep hv i hi hnf [] fst.entries.length hlen

/-- `removeMatchingEdges` commutes with projecting `Fin n` endpoints to `ℕ`. -/
theorem removeMatchingEdges_map_val {n : ℕ} (M es : List (Fin n × Fin n)) :
    removeMatchingEdges (M.map fun e => (e.1.val, e.2.val))
      (es.map fun e => (e.1.val, e.2.val)) =
      (removeMatchingEdges M es).map fun e => (e.1.val, e.2.val) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨a, b⟩
    simp only [List.map_cons, removeMatchingEdges, ih, removeMatchingEdge, List.eraseP_map]
    congr 1

/-! ### Transition simulation: `growStep` and `dualStep` -/

theorem RepState.entries_disj_of_ne {D : List (List ℕ)} {st : PhaseState D.length}
    {fst : FlatPhaseState} (hrep : RepState D st fst)
    {a b : ℕ} (ha : a < fst.entries.length) (hb : b < fst.entries.length) (hne : a ≠ b) :
    List.Disjoint (subIds fst.nodes (fst.entries[a]'ha).nodeId)
      (subIds fst.nodes (fst.entries[b]'hb).nodeId) := by
  have hpw := List.pairwise_iff_getElem.mp hrep.entries_disj
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h := hpw a b (by simp [ha]) (by simp [hb]) hlt
    simpa only [List.getElem_map] using h
  · have h := hpw b a (by simp [hb]) (by simp [ha]) hgt
    have h' : List.Disjoint (subIds fst.nodes (fst.entries[b]'hb).nodeId)
        (subIds fst.nodes (fst.entries[a]'ha).nodeId) := by
      simpa only [List.getElem_map] using h
    exact h'.symm

private theorem forall₂_filter {α β : Type*} {R : α → β → Prop} {p₁ : α → Bool} {p₂ : β → Bool}
    {l₁ : List α} {l₂ : List β} (h : List.Forall₂ R l₁ l₂) (hp : ∀ a b, R a b → p₁ a = p₂ b) :
    List.Forall₂ R (l₁.filter p₁) (l₂.filter p₂) := by
  induction h with
  | nil => exact .nil
  | cons hr _ ih =>
    simp only [List.filter_cons, hp _ _ hr]
    cases p₂ _
    · exact ih
    · exact .cons hr ih

theorem repState_growStep {D : List (List ℕ)} {st : PhaseState D.length} {fst : FlatPhaseState}
    (hrep : RepState D st fst) (hv : st.Valid (symmCost (finDist D)))
    {u v : Fin D.length} {y z : ForestEntry D.length} {fy fz : FlatEntry}
    {iy iz : ℕ} (hy₁ : iy < st.entries.length) (hy₂ : iy < fst.entries.length)
    (hyeq : st.entries[iy]'hy₁ = y) (hfyeq : fst.entries[iy]'hy₂ = fy)
    (hz₁ : iz < st.entries.length) (hz₂ : iz < fst.entries.length)
    (hzeq : st.entries[iz]'hz₁ = z) (hfzeq : fst.entries[iz]'hz₂ = fz)
    (hyz : y ≠ z) :
    RepState D (st.growStep u v y z) (flatGrowStep D.length fst u.val v.val fy fz) := by
  have hy_val : y.blossom.StructValid := hv.entry_structValid (hyeq ▸ List.getElem_mem hy₁)
  have hz_val : z.blossom.StructValid := hv.entry_structValid (hzeq ▸ List.getElem_mem hz₁)
  have hty := (hyeq ▸ hfyeq ▸ hrep.entries_rep iy hy₁ hy₂).1
  have htz := (hzeq ▸ hfzeq ▸ hrep.entries_rep iz hz₁ hz₂).1
  have hyb : flatBase fst.nodes D.length fy.nodeId = y.blossom.base.val :=
    hty.flatBase_eq_base hy_val
  have hzb : flatBase fst.nodes D.length fz.nodeId = z.blossom.base.val :=
    htz.flatBase_eq_base hz_val
  have hiyz : iy ≠ iz := fun h => by subst h; exact hyz (hyeq.symm.trans hzeq)
  have hfilt := forall₂_filter (entries_forall₂ hrep)
    (p₁ := fun fe => fe.blossom.base != y.blossom.base && fe.blossom.base != z.blossom.base)
    (p₂ := fun fe =>
      let b := flatBase fst.nodes D.length fe.nodeId
      b != flatBase fst.nodes D.length fy.nodeId && b != flatBase fst.nodes D.length fz.nodeId)
    fun fe ffe ⟨i, h₁, h₂, hfeq, hffeq⟩ => by
      have hti := (hfeq ▸ hffeq ▸ hrep.entries_rep i h₁ h₂).1
      have hbi := hti.flatBase_eq_base (hv.entry_structValid (hfeq ▸ List.getElem_mem h₁))
      dsimp only
      rw [hbi, hyb, hzb]
      by_cases h1 : fe.blossom.base = y.blossom.base
      · simp [h1]
      · have h1v : fe.blossom.base.val ≠ y.blossom.base.val := fun h => h1 (Fin.ext h)
        by_cases h2 : fe.blossom.base = z.blossom.base
        · simp [h2]
        · have h2v : fe.blossom.base.val ≠ z.blossom.base.val := fun h => h2 (Fin.ext h)
          rw [bne_iff_ne.mpr h1, bne_iff_ne.mpr h2, bne_iff_ne.mpr h1v, bne_iff_ne.mpr h2v]
  have hkept_rep : List.Forall₂ (RepEntry fst.nodes D.length)
      (st.entries.filter fun fe =>
        fe.blossom.base != y.blossom.base && fe.blossom.base != z.blossom.base)
      (fst.entries.filter fun fe =>
        let b := flatBase fst.nodes D.length fe.nodeId
        b != flatBase fst.nodes D.length fy.nodeId && b != flatBase fst.nodes D.length fz.nodeId) :=
    hfilt.imp fun _ _ ⟨i, h₁, h₂, hfeq, hffeq⟩ => hfeq ▸ hffeq ▸ hrep.entries_rep i h₁ h₂
  have htail_rep : List.Forall₂ (RepEntry fst.nodes D.length)
      [⟨y.blossom, .inner, some (u, v)⟩, ⟨z.blossom, .outer, some (y.blossom.base, z.blossom.base)⟩]
      [⟨fy.nodeId, 1, some (u.val, v.val)⟩,
       ⟨fz.nodeId, 0, some (flatBase fst.nodes D.length fy.nodeId,
         flatBase fst.nodes D.length fz.nodeId)⟩] := by
    refine .cons ⟨hty, rfl, rfl⟩ (.cons ⟨htz, rfl, ?_⟩ .nil)
    simp [hyb, hzb]
  have hall_rep := List.rel_append hkept_rep htail_rep
  refine ⟨hrep.vertexPot_len, hrep.vertexPot_eq, hall_rep.length_eq.symm,
    fun _ h₁ h₂ => hall_rep.get h₁ h₂, ?_, hrep.extMatch_eq, hrep.nodes_bounds⟩
  set keptF := fst.entries.filter fun fe =>
    let b := flatBase fst.nodes D.length fe.nodeId
    b != flatBase fst.nodes D.length fy.nodeId && b != flatBase fst.nodes D.length fz.nodeId
  have hkept_pw : (keptF.map fun fe => subIds fst.nodes fe.nodeId).Pairwise List.Disjoint :=
    hrep.entries_disj.sublist (List.filter_sublist.map _)
  have hkept_ne : ∀ ffe ∈ keptF,
      List.Disjoint (subIds fst.nodes ffe.nodeId) (subIds fst.nodes fy.nodeId) ∧
      List.Disjoint (subIds fst.nodes ffe.nodeId) (subIds fst.nodes fz.nodeId) := by
    intro ffe hmem
    have hmem_f := List.mem_filter.mp hmem
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem_f.1
    have hi_st : i < st.entries.length := hrep.entries_len ▸ hi
    have hbi := (hrep.entries_rep i hi_st hi).1.flatBase_eq_base
      (hv.entry_structValid (List.getElem_mem hi_st))
    have hcond := hmem_f.2
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, hbi, hyb, hzb] at hcond
    have hniy : i ≠ iy := fun h => hcond.1 (by subst h; rw [hyeq])
    have hniz : i ≠ iz := fun h => hcond.2 (by subst h; rw [hzeq])
    exact ⟨hfyeq ▸ hrep.entries_disj_of_ne hi hy₂ hniy,
      hfzeq ▸ hrep.entries_disj_of_ne hi hz₂ hniz⟩
  simp only [flatGrowStep, List.map_append, List.map_cons, List.map_nil, List.pairwise_append]
  refine ⟨hkept_pw, ?_, ?_⟩
  · simp [hfyeq ▸ hfzeq ▸ hrep.entries_disj_of_ne hy₂ hz₂ hiyz]
  · intro s₁ hs₁ s₂ hs₂
    obtain ⟨ffe, hffe, rfl⟩ := List.mem_map.mp hs₁
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs₂
    rcases hs₂ with rfl | rfl
    · exact (hkept_ne ffe hffe).1
    · exact (hkept_ne ffe hffe).2

/-- Finding the top-level entry whose vertex set contains `v` uniquely returns `fst.entries[i]`. -/
theorem RepState.find?_entries_verts {D : List (List ℕ)} {st : PhaseState D.length}
    {fst : FlatPhaseState} (hrep : RepState D st fst) (hv : st.Valid (symmCost (finDist D)))
    {i : ℕ} (hi₁ : i < st.entries.length) (hi₂ : i < fst.entries.length) {v : Fin D.length}
    (hv_in : v ∈ (st.entries[i]'hi₁).blossom.verts) :
    (fst.entries.find? fun fe => (flatVerts fst.nodes D.length fe.nodeId).contains v.val) =
      some (fst.entries[i]'hi₂) := by
  cases hf :
      fst.entries.find? fun fe => (flatVerts fst.nodes D.length fe.nodeId).contains v.val with
  | none =>
    have hnone := List.find?_eq_none.mp hf _ (List.getElem_mem hi₂)
    rw [(hrep.entries_rep i hi₁ hi₂).1.flatVerts_contains_fin
      (hv.entry_structValid (List.getElem_mem hi₁))] at hnone
    exact absurd (decide_eq_true hv_in) hnone
  | some ffe =>
    obtain ⟨k, hk₂, hget⟩ := List.mem_iff_getElem.mp (List.mem_of_find?_eq_some hf)
    have hk₁ : k < st.entries.length := hrep.entries_len ▸ hk₂
    have hp := List.find?_some hf
    rw [← hget, (hrep.entries_rep k hk₁ hk₂).1.flatVerts_contains_fin
      (hv.entry_structValid (List.getElem_mem hk₁))] at hp
    have hki : k = i := hv.unique_entry_idx hk₁ hi₁ (of_decide_eq_true hp) hv_in
    exact congrArg some (hki ▸ hget.symm)

/-- Finding a top-level entry by its `nodeId` uniquely returns `fst.entries[i]`. -/
theorem RepState.find?_entries_nodeId {D : List (List ℕ)} {st : PhaseState D.length}
    {fst : FlatPhaseState} (hrep : RepState D st fst)
    {i : ℕ} (hi₂ : i < fst.entries.length) :
    (fst.entries.find? fun fe => fe.nodeId == (fst.entries[i]'hi₂).nodeId) =
      some (fst.entries[i]'hi₂) := by
  obtain ⟨ffe, hfm, hfind, hnid⟩ := List.find?_of_mem_map (f := FlatEntry.nodeId)
    (List.mem_map_of_mem (List.getElem_mem hi₂))
  obtain ⟨k, hk₂, rfl⟩ := List.mem_iff_getElem.mp hfm
  have hki : k = i := by
    by_contra hne
    exact hrep.entries_disj_of_ne hk₂ hi₂ hne
      (hrep.entries_rep k (hrep.entries_len ▸ hk₂) hk₂).1.self_mem_subIds
      (hnid ▸ (hrep.entries_rep i (hrep.entries_len ▸ hi₂) hi₂).1.self_mem_subIds)
  exact hki ▸ hfind

/-- Node-update specification for `flatDualStep`: preserves `TreeNode` (with `updateTopWeight`) and
`subIds` for every top-level entry. -/
theorem RepState.dualStep_treeNode {D : List (List ℕ)} {st : PhaseState D.length}
    {fst : FlatPhaseState} (hrep : RepState D st fst) (Δ : ℕ)
    (i : ℕ) (h₁ : i < st.entries.length) (h₂ : i < fst.entries.length) :
    TreeNode (flatDualStep D.length fst Δ).nodes D.length (fst.entries[i]'h₂).nodeId
      ((st.entries[i]'h₁).blossom.updateTopWeight (st.entries[i]'h₁).label Δ) ∧
    subIds (flatDualStep D.length fst Δ).nodes (fst.entries[i]'h₂).nodeId =
      subIds fst.nodes (fst.entries[i]'h₂).nodeId := by
  set nodes' := (flatDualStep D.length fst Δ).nodes
  have hnodes_len : nodes'.length = fst.nodes.length := by simp [nodes', flatDualStep]
  have hstrict : ∀ k ∈ subIds fst.nodes (fst.entries[i]'h₂).nodeId,
      k ≠ (fst.entries[i]'h₂).nodeId → fst.nodes[k]? = nodes'[k]? := by
    intro k hk hne_self
    have hk_lt : k < fst.nodes.length := ((hrep.entries_rep i h₁ h₂).1.mem_subIds_le k hk).2
    have hfind_none : (fst.entries.find? fun fe => fe.nodeId == k) = none :=
      List.find?_eq_none.mpr fun fe hfe => by
        obtain ⟨j, hj₂, rfl⟩ := List.mem_iff_getElem.mp hfe
        rw [beq_iff_eq]
        rintro rfl
        rcases eq_or_ne j i with rfl | hji
        · exact hne_self rfl
        · exact hrep.entries_disj_of_ne h₂ hj₂ (Ne.symm hji) hk
            (hrep.entries_rep j (hrep.entries_len ▸ hj₂) hj₂).1.self_mem_subIds
    rw [List.getElem?_eq_getElem hk_lt, List.getElem?_eq_getElem (hnodes_len.symm ▸ hk_lt)]
    simp only [nodes', flatDualStep, List.getElem_map, List.getElem_zipIdx, Nat.zero_add,
      hfind_none, Option.elim_none]
    cases (fst.nodes[k]'hk_lt).isLeaf <;> simp
  obtain ⟨ht, hlbl, _⟩ := hrep.entries_rep i h₁ h₂
  generalize hfe_eq : st.entries[i]'h₁ = fe at ht hlbl
  rcases fe with ⟨b, lbl, par⟩
  dsimp only at ht hlbl ⊢
  cases ht with
  | @leaf _ v₀ hid hnd =>
    have hnd' : nodes'[(fst.entries[i]'h₂).nodeId]'(hnodes_len.symm ▸ hid) =
        ⟨true, v₀.val, 0, []⟩ := by
      simp [nodes', flatDualStep, List.getElem_zipIdx, hnd]
    exact ⟨TreeNode.leaf (hnodes_len.symm ▸ hid) hnd', by
      rw [TreeNode.subIds_leaf (hnodes_len.symm ▸ hid) hnd', TreeNode.subIds_leaf hid hnd]⟩
  | @node _ w head tail fslots hid hnd hlen hfields hchild hdisj =>
    have hsub_orig := TreeNode.subIds_eq_of_node hid hnd hlen hfields
    have hch_upd : ∀ (j : ℕ) (hj₁ : j < fslots.length) (hj₂ : j < (head :: tail).length),
        TreeNode nodes' D.length (fslots[j]'hj₁).child ((head :: tail)[j]'hj₂).sub ∧
        subIds nodes' (fslots[j]'hj₁).child = subIds fst.nodes (fslots[j]'hj₁).child := by
      intro j hj₁ hj₂
      refine (hchild j hj₁ hj₂).congr fun k hk => hstrict k ?_ (Nat.ne_of_lt <| by
        have := ((hchild j hj₁ hj₂).mem_subIds_le k hk).1
        have := (hfields j hj₁ hj₂).1
        omega)
      rw [hsub_orig]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨fslots[j]'hj₁, List.mem_reverse.mpr (List.getElem_mem hj₁), hk⟩)
    have hmap_sub : (fslots.map fun s => subIds nodes' s.child) =
        (fslots.map fun s => subIds fst.nodes s.child) :=
      List.ext_getElem (by simp) fun j hj _ => by
        simpa using (hch_upd j (by simpa using hj) (hlen ▸ by simpa using hj)).2
    have hnd_at : nodes'[(fst.entries[i]'h₂).nodeId]'(hnodes_len.symm ▸ hid) =
        ⟨false, 0, (match lbl with | .outer => w + Δ | .inner => w - Δ | .free => w), fslots⟩ := by
      simp only [nodes', flatDualStep, List.getElem_map, List.getElem_zipIdx, Nat.zero_add, hnd,
        Bool.false_eq_true, ↓reduceIte, hrep.find?_entries_nodeId h₂, Option.elim_some, hlbl]
      cases lbl <;> simp [encodeLabel]
    have ht_new : TreeNode nodes' D.length (fst.entries[i]'h₂).nodeId
        ((Blossom.node w head tail).updateTopWeight lbl Δ) := by
      cases lbl <;> exact TreeNode.node (hnodes_len.symm ▸ hid) hnd_at hlen hfields
        (fun j hj₁ hj₂ => (hch_upd j hj₁ hj₂).1) (hmap_sub ▸ hdisj)
    refine ⟨ht_new, ?_⟩
    rw [TreeNode.subIds_eq_of_node (hnodes_len.symm ▸ hid) hnd_at hlen hfields, hsub_orig]
    congr 1
    exact List.flatMap_congr fun s hs => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mp hs)
      exact (hch_upd j hj (hlen ▸ hj)).2

theorem repState_dualStep {D : List (List ℕ)} {st : PhaseState D.length} {fst : FlatPhaseState}
    (hrep : RepState D st fst) (hv : st.Valid (symmCost (finDist D)))
    (hexp : 0 < st.exposedCount) {Δ : ℕ}
    (hv' : (st.dualStep Δ).Valid (symmCost (finDist D))) :
    RepState D (st.dualStep Δ) (flatDualStep D.length fst Δ) := by
  set nodes' := (flatDualStep D.length fst Δ).nodes
  have hnodes_len : nodes'.length = fst.nodes.length := by simp [nodes', flatDualStep]
  refine ⟨by simp [flatDualStep], ?_, by simp [flatDualStep, PhaseState.dualStep, hrep.entries_len],
    ?_, ?_, hrep.extMatch_eq, ?_⟩
  · intro v
    obtain ⟨lb, hlb, hv_lb⟩ := hv.isPart.2.2 v
    obtain ⟨fe, hfe, hlb_eq⟩ := List.mem_map.mp hlb
    obtain ⟨i, hi₁, rfl⟩ := List.mem_iff_getElem.mp hfe
    have hi₂ : i < fst.entries.length := hrep.entries_len.symm ▸ hi₁
    have hv_in : v ∈ (st.entries[i]'hi₁).blossom.verts := by
      have hbeq : (st.entries[i]'hi₁).blossom = lb.blossom := congrArg LabeledBlossom.blossom hlb_eq
      exact hbeq ▸ hv_lb
    obtain ⟨ht_i, hlbl_i, _⟩ := hrep.entries_rep i hi₁ hi₂
    have hvp : fst.vertexPot[v.val]?.getD 0 = st.vertexPot v := by
      simpa only [List.getD_eq_getElem?_getD] using hrep.vertexPot_eq v
    simp only [flatDualStep, PhaseState.dualStep, DualState.update, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range v.isLt, Option.map_some, Option.getD_some,
      hrep.find?_entries_verts hv hi₁ hi₂ hv_in, Option.elim_some, hvp,
      DualState.findTop_eq_some_of_mem hv.isPart hlb hv_lb, ← hlb_eq]
    rcases hst_i : st.entries[i]'hi₁ with ⟨b, lbl, par⟩
    rw [hst_i] at ht_i hlbl_i
    cases ht_i with
    | @leaf _ v₀ hid hnd =>
      simp only [List.getElem?_eq_getElem hid, Option.getD_some, hnd, ↓reduceIte, hlbl_i]
      cases lbl <;> simp [encodeLabel, PhaseState.toDualState]
    | @node _ w _ _ fslots hid hnd _ _ _ _ =>
      simp [List.getElem?_eq_getElem hid, hnd, PhaseState.toDualState]
  · intro i h₁ h₂
    simp only [PhaseState.dualStep, List.length_map] at h₁
    simp only [PhaseState.dualStep, List.getElem_map]
    obtain ⟨_, hlbl, hpar⟩ := hrep.entries_rep i h₁ h₂
    exact ⟨(hrep.dualStep_treeNode Δ i h₁ h₂).1, hlbl, hpar⟩
  · have hmap_eq : (fst.entries.map fun fe => subIds nodes' fe.nodeId) =
        (fst.entries.map fun fe => subIds fst.nodes fe.nodeId) :=
      List.ext_getElem (by simp) fun i hi _ => by
        simpa using (hrep.dualStep_treeNode Δ i (hrep.entries_len ▸ by simpa using hi)
          (by simpa using hi)).2
    exact hmap_eq.symm ▸ hrep.entries_disj
  · intro nd' hnd'
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hnd'
    have hk_orig : k < fst.nodes.length := hnodes_len ▸ hk
    obtain ⟨hv_b, hw_b, hsl_b, hs_b⟩ := hrep.nodes_bounds _ (List.getElem_mem hk_orig)
    have hs_b' : ∀ s ∈ (fst.nodes[k]'hk_orig).slots,
        s.child < nodes'.length ∧ s.exitVert < D.length ∧ s.nextEntry < D.length :=
      fun s hs => ⟨hnodes_len.symm ▸ (hs_b s hs).1, (hs_b s hs).2⟩
    simp only [flatDualStep, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
    by_cases hleaf : (fst.nodes[k]'hk_orig).isLeaf = true
    · simpa only [hleaf, ↓reduceIte] using ⟨hv_b, hw_b, hsl_b, hs_b'⟩
    · simp only [hleaf]
      cases hf : fst.entries.find? fun fe => fe.nodeId == k with
      | none => exact ⟨hv_b, hw_b, hsl_b, hs_b'⟩
      | some ffe =>
        obtain ⟨i, hi₂, hget_fe⟩ := List.mem_iff_getElem.mp (List.mem_of_find?_eq_some hf)
        have hi₁ : i < st.entries.length := hrep.entries_len ▸ hi₂
        have hnid_eq : (fst.entries[i]'hi₂).nodeId = k := by
          simpa [← hget_fe] using List.find?_some hf
        obtain ⟨ht_i, hlbl_i, _⟩ := hrep.entries_rep i hi₁ hi₂
        rcases hfe_eq : st.entries[i]'hi₁ with ⟨b, lbl, par⟩
        rw [hfe_eq] at ht_i hlbl_i
        cases ht_i with
        | @leaf _ v₀ _ hnd =>
          have hnd_k : fst.nodes[k]'hk_orig = ⟨true, v₀.val, 0, []⟩ := by
            simpa only [hnid_eq] using hnd
          simp [hnd_k] at hleaf
        | @node _ w head tail fslots _ hnd _ _ _ _ =>
          have hnd_k : fst.nodes[k]'hk_orig = ⟨false, 0, w, fslots⟩ := by
            simpa only [hnid_eq] using hnd
          rw [hnd_k] at hw_b hsl_b hs_b'
          simp only [Bool.false_eq_true, ↓reduceIte, Option.elim_some, ← hget_fe, hlbl_i, hnd_k]
          cases lbl with
          | outer =>
            have hlb_mem : (⟨Blossom.node (w + Δ) head tail, .outer⟩ : LabeledBlossom D.length) ∈
                (st.dualStep Δ).toDualState.topLevel :=
              List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, List.getElem_mem hi₁, by rw [hfe_eq]⟩, rfl⟩
            have hodd_mem : ((Blossom.node (w + Δ) head tail).verts, w + Δ) ∈
                (Blossom.node (w + Δ) head tail).oddSetEntries :=
              Blossom.oddSetEntries_node _ _ _ ▸ List.mem_cons_self
            have hB_mem : (⟨(Blossom.node (w + Δ) head tail).verts, w + Δ,
                Blossom.odd_card_of_mem_oddSetEntries (hv'.isPart.1 _ hlb_mem) _ hodd_mem⟩ :
                OddSet D.length) ∈
                ((st.dualStep Δ).toDualState.toOddSetDual hv'.isPart).oddSets := by
              simp only [DualState.toOddSetDual, Blossom.toOddSets, List.mem_flatMap, List.mem_map,
                List.mem_attach, true_and, Subtype.exists]
              exact ⟨_, hlb_mem, _, hodd_mem, rfl⟩
            simp only [encodeLabel, beq_self_eq_true, ↓reduceIte]
            exact ⟨Nat.zero_le _, hv'.oddSet_weight_le (by rwa [PhaseState.exposedCount_dualStep])
              (symmCost_finDist_le_listMax D) hB_mem, hsl_b, hs_b'⟩
          | inner =>
            exact ⟨Nat.zero_le _, (Nat.sub_le w Δ).trans hw_b, hsl_b, hs_b'⟩
          | free =>
            exact ⟨Nat.zero_le _, hw_b, hsl_b, hs_b'⟩

end Cslib.Complexity.Matching
