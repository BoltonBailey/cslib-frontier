/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Algorithms.Lean.TreeDecomposition.FeedbackMorse.Basic
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.EdgeNice
import CslibFrontier.Foundations.Data.List.InsertIdx
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Tactic.Linarith

/-!
# Edge-Refined Nice Tree Decompositions and Boundary Order Surgery

Refines rooted nice tree decompositions (`SimpleGraph.NiceTreeDecomposition`) with directed
arc-introduction semantics on `Cslib.SimpleGraph.EdgeNiceTree` for loopless digraphs and provides
boundary-order insertion and merging combinators for treewidth dynamic programming.

## Main definitions
* `processedGraph`, `DigraphValid`, `refineNiceTree`, `extendOrderIntro`, `mergeAlongBoundary`.

## Main results
* `refineNiceTree_decomposition`: width-preserving linear-size refinement to a `DigraphValid`
  `SimpleGraph.EdgeNiceTree`.
-/

public section

namespace Cslib.Algorithms.Lean.TreeDecomposition.FeedbackMorse

open Cslib.SimpleGraph

/-! ### Sublist index-order preservation and `insertIdx` filtering -/

/-- Along any sublist of a duplicate-free list, relative `idxOf` order is preserved for elements of
the sublist. -/
theorem sublist_idxOf_lt_iff {V : Type*} [DecidableEq V] {l₁ l₂ : List V}
    (hsub : l₁.Sublist l₂) (hnodup : l₂.Nodup) {a b : V} (ha : a ∈ l₁) (hb : b ∈ l₁) :
    l₁.idxOf a < l₁.idxOf b ↔ l₂.idxOf a < l₂.idxOf b := by
  induction hsub with
  | slnil => simp at ha
  | @cons xs ys x h ih =>
    obtain ⟨hx, hnd⟩ := List.nodup_cons.mp hnodup
    simpa [List.idxOf_cons_ne _ (show x ≠ a from fun e => hx (e ▸ h.subset ha)),
      List.idxOf_cons_ne _ (show x ≠ b from fun e => hx (e ▸ h.subset hb))] using ih hnd ha hb
  | @cons_cons xs ys x h ih =>
    obtain ⟨hx, hnd⟩ := List.nodup_cons.mp hnodup
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · simp
    · simp [List.idxOf_cons_ne _ (show a ≠ b from fun e => hx (e ▸ h.subset hb'))]
    · simp [List.idxOf_cons_ne _ (show b ≠ a from fun e => hx (e ▸ h.subset ha'))]
    · simpa [List.idxOf_cons_ne _ (show x ≠ a from fun e => hx (e ▸ h.subset ha')),
        List.idxOf_cons_ne _ (show x ≠ b from fun e => hx (e ▸ h.subset hb'))] using
        ih hnd ha' hb'

/-- Filtering `g.insertIdx i v` away from `v` recovers `g` whenever `v ∉ g` and `i ≤ g.length`. -/
theorem filter_ne_insertIdx {V : Type*} [DecidableEq V] {g : List V} {v : V} (hv : v ∉ g)
    {i : ℕ} (hi : i ≤ g.length) : (g.insertIdx i v).filter (· ≠ v) = g := by
  rw [List.insertIdx_eq_take_append_cons_drop v hi, List.filter_append,
    List.filter_cons_of_neg (by simp), ← List.filter_append, List.take_append_drop]
  exact List.filter_eq_self.mpr fun x hx => decide_eq_true fun h => hv (h ▸ hx)

/-! ### Directed arc semantics on `SimpleGraph.EdgeNiceTree` -/

section DirectedSemantics

variable {V : Type*}

/-- Single directed arc digraph `(u, v)`. -/
@[expose] def singleArc (u v : V) : _root_.Digraph V where
  Adj a b := a = u ∧ b = v

@[simp]
theorem singleArc_adj (u v a b : V) : (singleArc u v).Adj a b ↔ a = u ∧ b = v :=
  Iff.rfl

/-- Processed directed subgraph `G_t` at node `t`, consisting of all arcs introduced in the
subtree of `t`. -/
@[expose] def processedGraph : SimpleGraph.EdgeNiceTree V → _root_.Digraph V
  | .leaf => ⊥
  | .introduceVertex _ c => processedGraph c
  | .introduceEdge u v c => processedGraph c ⊔ singleArc u v
  | .forget _ c => processedGraph c
  | .join l r => processedGraph l ⊔ processedGraph r

@[simp] theorem processedGraph_leaf :
    processedGraph (SimpleGraph.EdgeNiceTree.leaf : SimpleGraph.EdgeNiceTree V) = ⊥ := rfl
@[simp] theorem processedGraph_introduceVertex (v : V) (c : SimpleGraph.EdgeNiceTree V) :
    processedGraph (.introduceVertex v c) = processedGraph c := rfl
@[simp] theorem processedGraph_introduceEdge (u v : V) (c : SimpleGraph.EdgeNiceTree V) :
    processedGraph (.introduceEdge u v c) = processedGraph c ⊔ singleArc u v := rfl
@[simp] theorem processedGraph_forget (v : V) (c : SimpleGraph.EdgeNiceTree V) :
    processedGraph (.forget v c) = processedGraph c := rfl
@[simp] theorem processedGraph_join (l r : SimpleGraph.EdgeNiceTree V) :
    processedGraph (.join l r) = processedGraph l ⊔ processedGraph r := rfl

section Decidable

variable [DecidableEq V]

/-- Structural validity of a `SimpleGraph.EdgeNiceTree` for directed feedback Morse DP:
each introduced vertex is fresh in its child subtree, each introduced arc connects distinct
vertices in the child bag without duplicating an earlier arc, each forgotten vertex belongs to
the child bag, and join children share identical bags, disjoint forgotten subtrees, and
identical induced arcs on their common bag. -/
@[expose] def DigraphValid : SimpleGraph.EdgeNiceTree V → Prop
  | .leaf => True
  | .introduceVertex v c => v ∉ c.subtreeVerts ∧ DigraphValid c
  | .introduceEdge u v c =>
      u ∈ c.bag ∧ v ∈ c.bag ∧ u ≠ v ∧ ¬ (processedGraph c).Adj u v ∧ DigraphValid c
  | .forget v c => v ∈ c.bag ∧ DigraphValid c
  | .join l r =>
      l.bag = r.bag ∧
      Disjoint (l.subtreeVerts \ l.bag) r.subtreeVerts ∧
      (∀ u ∈ l.bag, ∀ v ∈ l.bag, (processedGraph l).Adj u v ↔ (processedGraph r).Adj u v) ∧
      DigraphValid l ∧ DigraphValid r

@[simp] theorem digraphValid_leaf :
    DigraphValid (SimpleGraph.EdgeNiceTree.leaf : SimpleGraph.EdgeNiceTree V) := trivial
@[simp] theorem digraphValid_introduceVertex_iff (v : V) (c : SimpleGraph.EdgeNiceTree V) :
    DigraphValid (.introduceVertex v c) ↔ v ∉ c.subtreeVerts ∧ DigraphValid c := Iff.rfl
@[simp] theorem digraphValid_introduceEdge_iff (u v : V) (c : SimpleGraph.EdgeNiceTree V) :
    DigraphValid (.introduceEdge u v c) ↔
      u ∈ c.bag ∧ v ∈ c.bag ∧ u ≠ v ∧ ¬ (processedGraph c).Adj u v ∧ DigraphValid c := Iff.rfl
@[simp] theorem digraphValid_forget_iff (v : V) (c : SimpleGraph.EdgeNiceTree V) :
    DigraphValid (.forget v c) ↔ v ∈ c.bag ∧ DigraphValid c := Iff.rfl
@[simp] theorem digraphValid_join_iff (l r : SimpleGraph.EdgeNiceTree V) :
    DigraphValid (.join l r) ↔
      l.bag = r.bag ∧ Disjoint (l.subtreeVerts \ l.bag) r.subtreeVerts ∧
      (∀ u ∈ l.bag, ∀ v ∈ l.bag, (processedGraph l).Adj u v ↔ (processedGraph r).Adj u v) ∧
      DigraphValid l ∧ DigraphValid r := Iff.rfl

/-- Every arc of `processedGraph t` is loopless and has both endpoints inside `t.subtreeVerts`. -/
theorem DigraphValid.adj_mem_subtreeVerts {t : SimpleGraph.EdgeNiceTree V} (ht : DigraphValid t)
    {a b : V} (hab : (processedGraph t).Adj a b) :
    a ∈ t.subtreeVerts ∧ b ∈ t.subtreeVerts ∧ a ≠ b := by
  induction t with
  | leaf => exact hab.elim
  | introduceVertex _ _ ih =>
    exact (ih ht.2 hab).imp Finset.mem_insert_of_mem (And.imp_left Finset.mem_insert_of_mem)
  | introduceEdge _ _ c ih =>
    rcases hab with hab | ⟨rfl, rfl⟩
    · exact ih ht.2.2.2.2 hab
    · exact ⟨c.bag_subset_subtreeVerts ht.1, c.bag_subset_subtreeVerts ht.2.1, ht.2.2.1⟩
  | forget _ _ ih => exact ih ht.2 hab
  | join _ _ ihL ihR =>
    exact hab.elim
      (fun h => (ihL ht.2.2.2.1 h).imp (Finset.mem_union_left _)
        (And.imp_left (Finset.mem_union_left _)))
      (fun h => (ihR ht.2.2.2.2 h).imp (Finset.mem_union_right _)
        (And.imp_left (Finset.mem_union_right _)))

end Decidable

end DirectedSemantics

/-! ### Refining `SimpleGraph.NiceTreeDecomposition` into `SimpleGraph.EdgeNiceTree` -/

section Refinement

private def addArcList {V : Type*} :
    List (V × V) → SimpleGraph.EdgeNiceTree V → SimpleGraph.EdgeNiceTree V
  | [], t => t
  | (u, v) :: es, t => .introduceEdge u v (addArcList es t)

@[local simp] private theorem addArcList_bag {V : Type*} [DecidableEq V] (es : List (V × V))
    (t : SimpleGraph.EdgeNiceTree V) : (addArcList es t).bag = t.bag := by
  induction es <;> simp [addArcList, SimpleGraph.EdgeNiceTree.bag, *]

@[local simp] private theorem addArcList_subtreeVerts {V : Type*} [DecidableEq V]
    (es : List (V × V)) (t : SimpleGraph.EdgeNiceTree V) :
    (addArcList es t).subtreeVerts = t.subtreeVerts := by
  induction es <;> simp [addArcList, SimpleGraph.EdgeNiceTree.subtreeVerts, *]

private theorem addArcList_size {V : Type*} (es : List (V × V)) (t : SimpleGraph.EdgeNiceTree V) :
    (addArcList es t).size = t.size + es.length := by
  induction es with
  | nil => simp [addArcList]
  | cons _ _ ih => simp [addArcList, SimpleGraph.EdgeNiceTree.size, ih]; omega

@[local simp] private theorem addArcList_maxBagCard {V : Type*} [DecidableEq V] (es : List (V × V))
    (t : SimpleGraph.EdgeNiceTree V) : (addArcList es t).maxBagCard = t.maxBagCard := by
  induction es <;> simp [addArcList, SimpleGraph.EdgeNiceTree.maxBagCard, *]

@[local simp] private theorem addArcList_processedGraph_adj {V : Type*} (es : List (V × V))
    (t : SimpleGraph.EdgeNiceTree V) (a b : V) :
    (processedGraph (addArcList es t)).Adj a b ↔ (processedGraph t).Adj a b ∨ (a, b) ∈ es := by
  induction es with
  | nil => simp [addArcList]
  | cons e _ ih =>
    rcases e with ⟨u, v⟩
    simp [addArcList, ih, or_comm, or_assoc]

private theorem addArcList_valid {V : Type*} [DecidableEq V] {es : List (V × V)}
    {t : SimpleGraph.EdgeNiceTree V} (hnodup : es.Nodup) (ht : DigraphValid t)
    (hes : ∀ p ∈ es, p.1 ∈ t.bag ∧ p.2 ∈ t.bag ∧ p.1 ≠ p.2 ∧
      ¬ (processedGraph t).Adj p.1 p.2) :
    DigraphValid (addArcList es t) := by
  induction es with
  | nil => exact ht
  | cons e es ih =>
    obtain ⟨hnm, hnd⟩ := List.nodup_cons.mp hnodup
    obtain ⟨hu, hv, hne, hadj⟩ := hes e List.mem_cons_self
    exact ⟨by simpa using hu, by simpa using hv, hne, by simp [hadj, hnm],
      ih hnd fun p hp => hes p (List.mem_cons_of_mem _ hp)⟩

/-- The arcs of `D` between `v` and the other vertices of `B`, in either direction. -/
private noncomputable def introArcs {V : Type*} [DecidableEq V] (D : _root_.Digraph V) (v : V)
    (B : Finset V) : Finset (V × V) :=
  haveI := Classical.decRel D.Adj
  (B.erase v ×ˢ {v} ∪ {v} ×ˢ B.erase v).filter fun p => D.Adj p.1 p.2

private theorem mem_introArcs {V : Type*} [DecidableEq V] {D : _root_.Digraph V} {v : V}
    {B : Finset V} {a b : V} :
    (a, b) ∈ introArcs D v B ↔ (a = v ∧ b ∈ B ∨ b = v ∧ a ∈ B) ∧ a ≠ b ∧ D.Adj a b := by
  simp only [introArcs, Finset.mem_filter, Finset.mem_union, Finset.mem_product,
    Finset.mem_erase, Finset.mem_singleton]
  grind

private theorem card_introArcs_le {V : Type*} [DecidableEq V] (D : _root_.Digraph V) (v : V)
    (B : Finset V) : (introArcs D v B).card ≤ 2 * B.card := by
  classical
  finset_card [introArcs,
    (by rw [Finset.card_product, Finset.card_singleton, mul_one] : (B.erase v ×ˢ {v}).card = _),
    (by rw [Finset.card_product, Finset.card_singleton, one_mul] : ({v} ×ˢ B.erase v).card = _)]

/-- Canonical introduce-edge refinement of a `SimpleGraph.NiceTree V` for a loopless digraph `D`:
immediately above each `introduce v child` node, introduce every arc of `D` between `v` and
`child.bag`. -/
noncomputable def refineNiceTree {V : Type*} [DecidableEq V] (D : _root_.Digraph V) :
    SimpleGraph.NiceTree V → SimpleGraph.EdgeNiceTree V
  | .leaf => .leaf
  | .introduce v child =>
      addArcList (introArcs D v child.bag).toList (.introduceVertex v (refineNiceTree D child))
  | .forget v child => .forget v (refineNiceTree D child)
  | .join left right => .join (refineNiceTree D left) (refineNiceTree D right)

section RefineNiceTree

variable {V : Type*} [DecidableEq V] (D : _root_.Digraph V)

@[simp] private theorem refineNiceTree_bag (T : SimpleGraph.NiceTree V) :
    (refineNiceTree D T).bag = T.bag := by
  induction T <;> simp [refineNiceTree, SimpleGraph.NiceTree.bag, SimpleGraph.EdgeNiceTree.bag, *]

@[simp] private theorem refineNiceTree_subtreeVerts (T : SimpleGraph.NiceTree V) :
    (refineNiceTree D T).subtreeVerts = T.subtreeVerts := by
  induction T <;> simp [refineNiceTree, SimpleGraph.NiceTree.subtreeVerts,
    SimpleGraph.EdgeNiceTree.subtreeVerts, *]

@[simp] private theorem refineNiceTree_maxBagCard (T : SimpleGraph.NiceTree V) :
    (refineNiceTree D T).maxBagCard = T.maxBagCard := by
  induction T <;> simp [refineNiceTree, SimpleGraph.NiceTree.maxBagCard,
    SimpleGraph.EdgeNiceTree.maxBagCard, *]

/-- Each node of `T` becomes at most `2 * M + 1` nodes, where `M` bounds the bag sizes of `T`. -/
private theorem refineNiceTree_size_le {T : SimpleGraph.NiceTree V} {M : ℕ}
    (hM : T.maxBagCard ≤ M) : (refineNiceTree D T).size ≤ (2 * M + 1) * T.size := by
  induction T with
  | leaf => simp [refineNiceTree, SimpleGraph.EdgeNiceTree.size]
  | introduce v child ih =>
    simp only [SimpleGraph.NiceTree.maxBagCard, max_le_iff] at hM
    have := card_introArcs_le D v child.bag
    have := child.bag.card_le_card (Finset.subset_insert v _)
    simp only [refineNiceTree, addArcList_size, Finset.length_toList,
      SimpleGraph.EdgeNiceTree.size, SimpleGraph.NiceTree.size_introduce]
    nlinarith [ih hM.2]
  | forget _ _ ih =>
    simp only [refineNiceTree, SimpleGraph.EdgeNiceTree.size, SimpleGraph.NiceTree.size_forget]
    nlinarith [ih (le_trans (le_max_right _ _) hM)]
  | join _ _ ihL ihR =>
    simp only [refineNiceTree, SimpleGraph.EdgeNiceTree.size, SimpleGraph.NiceTree.size_join]
    nlinarith [ihL (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hM)),
      ihR (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hM))]

end RefineNiceTree

/-- Inductive correctness of `refineNiceTree`: establishes `DigraphValid` and ensures
`processedGraph` equals the induced subdigraph of `D` on `T.subtreeVerts`. -/
private theorem refineNiceTree_props {V : Type*} [DecidableEq V] {D : _root_.Digraph V}
    (hD : MorseDigraph.IsLoopless D) {T : SimpleGraph.NiceTree V} (hloc : T.LocalValid)
    (hedge : SimpleGraph.NiceTree.EdgesCovered D.toSimpleGraphInclusive T) :
    (∀ a b : V, (processedGraph (refineNiceTree D T)).Adj a b ↔
      a ∈ T.subtreeVerts ∧ b ∈ T.subtreeVerts ∧ D.Adj a b) ∧
    DigraphValid (refineNiceTree D T) := by
  induction T with
  | leaf => simp [refineNiceTree, SimpleGraph.NiceTree.subtreeVerts]
  | introduce v child ih =>
    obtain ⟨hv, hloc⟩ := hloc
    obtain ⟨hadj, hval⟩ := ih hloc (hedge.of_introduce hv)
    have hB {x : V} (hx : x ∈ child.subtreeVerts) (h : D.Adj v x ∨ D.Adj x v) : x ∈ child.bag := by
      have hxv : x ≠ v := fun e => hv (e ▸ hx)
      have hcov := hedge ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hxv.symm, h⟩)
        (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hx)
      exact (Finset.mem_insert.1
        (hcov.subset_bag_of_introduce hv (by simp) (by simp))).resolve_left hxv
    refine ⟨fun a b => ?_, addArcList_valid (Finset.nodup_toList _) ⟨by simpa, hval⟩ ?_⟩
    · have hBs := child.bag_subset_subtreeVerts
      simp only [refineNiceTree, addArcList_processedGraph_adj, processedGraph, hadj,
        Finset.mem_toList, mem_introArcs, SimpleGraph.NiceTree.subtreeVerts, Finset.mem_insert]
      exact ⟨by rintro (⟨ha, hb, hab⟩ | ⟨⟨rfl, hb⟩ | ⟨rfl, ha⟩, -, hab⟩)
                exacts [⟨.inr ha, .inr hb, hab⟩, ⟨.inl rfl, .inr (hBs hb), hab⟩,
                  ⟨.inr (hBs ha), .inl rfl, hab⟩],
        by rintro ⟨rfl | ha, rfl | hb, hab⟩
           exacts [(hD _ hab).elim, .inr ⟨.inl ⟨rfl, hB hb (.inl hab)⟩, fun h => hv (h ▸ hb), hab⟩,
             .inr ⟨.inr ⟨rfl, hB ha (.inr hab)⟩, fun h => hv (h ▸ ha), hab⟩, .inl ⟨ha, hb, hab⟩]⟩
    · rintro ⟨a, b⟩ hp
      obtain ⟨hend, hne, -⟩ := mem_introArcs.1 (Finset.mem_toList.1 hp)
      simp only [SimpleGraph.EdgeNiceTree.bag, processedGraph_introduceVertex, hadj,
        refineNiceTree_bag, Finset.mem_insert]
      rcases hend with ⟨rfl, hb⟩ | ⟨rfl, ha⟩
      exacts [⟨.inl rfl, .inr hb, hne, fun h => hv h.1⟩,
        ⟨.inr ha, .inl rfl, hne, fun h => hv h.2.1⟩]
  | forget _ _ ih =>
    obtain ⟨hadj, hval⟩ := ih hloc.2 hedge.of_forget
    exact ⟨hadj, by simpa using hloc.1, hval⟩
  | join left right ihL ihR =>
    obtain ⟨hbag, hdisj, hlL, hlR⟩ := hloc
    obtain ⟨hadjL, hvalL⟩ := ihL hlL (hedge.of_join_left hdisj)
    obtain ⟨hadjR, hvalR⟩ := ihR hlR (hedge.of_join_right hbag hdisj)
    refine ⟨fun a b => ?_, by simp [hbag], by simpa using hdisj, fun u hu w hw => ?_, hvalL, hvalR⟩
    · simp only [refineNiceTree, processedGraph_join, Digraph.sup_adj, hadjL, hadjR,
        SimpleGraph.NiceTree.subtreeVerts, Finset.mem_union]
      refine ⟨by rintro (⟨ha, hb, hab⟩ | ⟨ha, hb, hab⟩)
                 exacts [⟨.inl ha, .inl hb, hab⟩, ⟨.inr ha, .inr hb, hab⟩],
        fun ⟨ha, hb, hab⟩ => ?_⟩
      rcases hedge ((SimpleGraph.fromRel_adj _ _ _).2 ⟨fun h => hD _ (h ▸ hab), Or.inl hab⟩)
        (Finset.mem_union.2 ha) (Finset.mem_union.2 hb) with h | h | h
      · exact .inl ⟨left.bag_subset_subtreeVerts (h (by simp)),
          left.bag_subset_subtreeVerts (h (by simp)), hab⟩
      · have hs := SimpleGraph.NiceTree.coversFinset_subset_subtreeVerts h
        exact .inl ⟨hs (by simp), hs (by simp), hab⟩
      · have hs := SimpleGraph.NiceTree.coversFinset_subset_subtreeVerts h
        exact .inr ⟨hs (by simp), hs (by simp), hab⟩
    · simp only [refineNiceTree_bag] at hu hw
      simp [hadjL, hadjR, left.bag_subset_subtreeVerts hu, left.bag_subset_subtreeVerts hw,
        right.bag_subset_subtreeVerts (hbag ▸ hu), right.bag_subset_subtreeVerts (hbag ▸ hw)]

/-- Root properties when refining a full `SimpleGraph.NiceTreeDecomposition` of
`D.toSimpleGraphInclusive`: empty root bag, `subtreeVerts = Finset.univ`, `processedGraph = D`,
`DigraphValid`, `width ≤ N.width`, and `size ≤ (2 * N.width + 3) * N.size`. -/
theorem refineNiceTree_decomposition {V : Type*} [Fintype V] [DecidableEq V]
    {D : _root_.Digraph V} (hD : MorseDigraph.IsLoopless D)
    (N : (D.toSimpleGraphInclusive).NiceTreeDecomposition) :
    let t := refineNiceTree D N.tree
    t.bag = ∅ ∧
    t.subtreeVerts = Finset.univ ∧
    processedGraph t = D ∧
    DigraphValid t ∧
    t.maxBagCard ≤ N.width + 1 ∧
    t.size ≤ (2 * N.width + 3) * N.size := by
  obtain ⟨hadj, hval⟩ :=
    refineNiceTree_props hD N.localValid fun _ _ hab _ _ => N.exists_adj_mem_bag hab
  have hmax : N.tree.maxBagCard ≤ N.width + 1 :=
    (SimpleGraph.NiceTreeDecomposition.width_le_iff N).mp le_rfl
  refine ⟨by simp [N.bag_root], ?_, ?_, hval, by simpa using hmax,
    (refineNiceTree_size_le D le_rfl).trans (Nat.mul_le_mul_right _ (by omega))⟩
  · ext v
    simp [N.exists_mem_bag]
  · ext a b
    simp [hadj, N.exists_mem_bag]

end Refinement

/-! ### List surgery helpers (`extendOrderIntro` and `mergeAlongBoundary`) -/

section OrderSurgery

private def insertAfter {V : Type*} [DecidableEq V] (u v : V) : List V → List V
  | [] => [v]
  | x :: xs => if x = u then x :: v :: xs else x :: insertAfter u v xs

/-- Insert a fresh isolated vertex `v` into a child ordering `π_s` so that its restriction to
`insert v X_s` equals a given parent bag ordering `g'`. -/
def extendOrderIntro {V : Type*} [DecidableEq V] (v : V) (g' π_s : List V) : List V :=
  match g'.idxOf v with
  | 0 => v :: π_s
  | k + 1 =>
    match g'[k]? with
    | some u => insertAfter u v π_s
    | none => v :: π_s

theorem extendOrderIntro_props {V : Type*} [DecidableEq V] {W_s X_s : Finset V} {v : V}
    {g' π_s : List V} (hX_sub : X_s ⊆ W_s) (hv_not_W : v ∉ W_s)
    (hg' : IsVertexOrder (insert v X_s) g') (hπ_s : IsVertexOrder W_s π_s)
    (hfil : π_s.filter (· ∈ X_s) = g'.erase v) :
    let π_t := extendOrderIntro v g' π_s
    IsVertexOrder (insert v W_s) π_t ∧
      π_s.Sublist π_t ∧
      π_t.filter (· ∈ insert v X_s) = g' := by
  have hv_not_π : v ∉ π_s := fun h => hv_not_W ((hπ_s.2 v).mp h)
  have hfil_ins {l : List V} (hv : v ∉ l) : l.filter (· ∈ insert v X_s) = l.filter (· ∈ X_s) :=
    List.filter_congr fun x hx => by simp [show x ≠ v from fun e => hv (e ▸ hx)]
  obtain ⟨g₁, g₂, rfl⟩ := List.append_of_mem ((hg'.2 v).mpr (Finset.mem_insert_self v X_s))
  have hv_not_g₁ : v ∉ g₁ := fun h => (List.nodup_append.mp hg'.1).2.2 v h v List.mem_cons_self rfl
  have herase : (g₁ ++ v :: g₂).erase v = g₁ ++ g₂ := by
    rw [List.erase_append_right _ hv_not_g₁, List.erase_cons_head]
  have hidx : (g₁ ++ v :: g₂).idxOf v = g₁.length := by
    rw [List.idxOf_append_of_notMem hv_not_g₁, List.idxOf_cons_self, Nat.add_zero]
  rcases List.eq_nil_or_concat g₁ with rfl | ⟨p, u, rfl⟩
  · rw [show extendOrderIntro v ([] ++ v :: g₂) π_s = v :: π_s by simp [extendOrderIntro]]
    refine ⟨⟨List.nodup_cons.mpr ⟨hv_not_π, hπ_s.1⟩, fun _ => by simp [hπ_s.2]⟩,
      .cons v (.refl _), ?_⟩
    rw [List.filter_cons_of_pos (by simp), hfil_ins hv_not_π, hfil, herase]
    rfl
  · simp only [List.concat_eq_append, List.append_assoc, List.singleton_append,
      List.length_append, List.length_singleton] at hg' hv_not_g₁ herase hidx ⊢
    have hu_X : u ∈ X_s := (Finset.mem_insert.mp ((hg'.2 u).mp (by simp))).resolve_left
      fun e => hv_not_g₁ (by simp [e])
    obtain ⟨l₁, l₂, hl_eq⟩ := List.append_of_mem ((hπ_s.2 u).mpr (hX_sub hu_X))
    have hu_not_l₁ : u ∉ l₁ := fun h =>
      (List.nodup_append.mp (hl_eq ▸ hπ_s.1)).2.2 u h u List.mem_cons_self rfl
    have hins : ∀ l, u ∉ l → insertAfter u v (l ++ u :: l₂) = l ++ u :: v :: l₂ := fun l => by
      induction l with
      | nil => exact fun _ => by simp [insertAfter]
      | cons x xs ih =>
        intro h
        simp only [List.mem_cons, not_or] at h
        simp [insertAfter, Ne.symm h.1, ih h.2]
    rw [show extendOrderIntro v (p ++ u :: v :: g₂) π_s = insertAfter u v π_s by
      simp [extendOrderIntro, hidx], hl_eq, hins l₁ hu_not_l₁]
    have hperm : (l₁ ++ u :: v :: l₂).Perm (v :: (l₁ ++ u :: l₂)) := by
      simpa [List.append_assoc] using List.perm_middle (l₁ := l₁ ++ [u]) (l₂ := l₂) (a := v)
    have hfil' : l₁.filter (· ∈ X_s) ++ u :: l₂.filter (· ∈ X_s) = p ++ u :: g₂ := by
      simpa [hl_eq, hu_X, herase] using hfil
    have hu_not_p : u ∉ p := fun h => (List.nodup_append.mp hg'.1).2.2 u h u List.mem_cons_self rfl
    have hlen : (l₁.filter (· ∈ X_s)).length = p.length := by
      have := congrArg (List.idxOf u) hfil'
      simpa [List.idxOf_append_of_notMem, hu_not_l₁, hu_not_p] using this
    obtain ⟨hp₁, hp₂⟩ := List.append_inj hfil' hlen
    refine ⟨⟨hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hl_eq ▸ hv_not_π, hl_eq ▸ hπ_s.1⟩),
        fun z => by simp [hperm.mem_iff, ← hl_eq, hπ_s.2]⟩,
      List.Sublist.append_left (.cons_cons u (.cons v (.refl _))) l₁, ?_⟩
    rw [hl_eq] at hv_not_π
    rw [List.filter_append, List.filter_cons_of_pos (by simp [hu_X]),
      List.filter_cons_of_pos (by simp), hfil_ins (l := l₁) fun h => hv_not_π (by simp [h]),
      hfil_ins (l := l₂) fun h => hv_not_π (by simp [h]), hp₁, (List.cons.inj hp₂).2]

/-- Interleave two orderings `π₁` and `π₂` that agree on `X_t` (`g`) gap-by-gap along `g`. -/
def mergeAlongBoundary {V : Type*} [DecidableEq V] (X_t : Finset V) :
    List V → List V → List V → List V
  | [], π₁, π₂ => π₁ ++ π₂
  | x :: gs, π₁, π₂ =>
      let a₁ := π₁.takeWhile (· ∉ X_t)
      let b₁ := (π₁.dropWhile (· ∉ X_t)).tail
      let a₂ := π₂.takeWhile (· ∉ X_t)
      let b₂ := (π₂.dropWhile (· ∉ X_t)).tail
      a₁ ++ a₂ ++ (x :: mergeAlongBoundary X_t gs b₁ b₂)

private theorem takeWhile_dropWhile_not_mem_decomp {V : Type*} [DecidableEq V] {X_t : Finset V}
    {x : V} {gs π : List V} (hfil : π.filter (· ∈ X_t) = x :: gs) :
    π = π.takeWhile (· ∉ X_t) ++ (x :: (π.dropWhile (· ∉ X_t)).tail) ∧
      (∀ z ∈ π.takeWhile (· ∉ X_t), z ∉ X_t) ∧
      (π.dropWhile (· ∉ X_t)).tail.filter (· ∈ X_t) = gs := by
  induction π with
  | nil => simp at hfil
  | cons a as ih =>
    by_cases ha : a ∈ X_t
    · simp only [ha, decide_true, List.filter_cons_of_pos, List.cons.injEq] at hfil
      obtain ⟨rfl, rfl⟩ := hfil
      simp [ha]
    · simp only [ha, decide_false, Bool.false_eq_true, not_false_eq_true, decide_true,
        List.filter_cons_of_neg, List.takeWhile_cons_of_pos, List.dropWhile_cons_of_pos] at hfil ⊢
      obtain ⟨heq, hnot, htail⟩ := ih hfil
      exact ⟨congrArg (a :: ·) heq, fun z hz => (List.mem_cons.mp hz).elim (· ▸ ha) (hnot z), htail⟩

theorem mergeAlongBoundary_props {V : Type*} [DecidableEq V] {X_t W₁ W₂ : Finset V}
    (hdisj : Disjoint (W₁ \ X_t) W₂)
    {g π₁ π₂ : List V} (hg : IsVertexOrder X_t g)
    (hπ₁ : IsVertexOrder W₁ π₁) (hπ₂ : IsVertexOrder W₂ π₂)
    (hfil₁ : π₁.filter (· ∈ X_t) = g) (hfil₂ : π₂.filter (· ∈ X_t) = g) :
    let π := mergeAlongBoundary X_t g π₁ π₂
    IsVertexOrder (W₁ ∪ W₂) π ∧
      π₁.Sublist π ∧
      π₂.Sublist π ∧
      π.filter (· ∈ X_t) = g := by
  suffices ∀ (gs π₁ π₂ : List V), (∀ z ∈ gs, z ∈ X_t) → π₁.Nodup → π₂.Nodup →
      (∀ z ∈ π₁, z ∉ X_t → z ∉ π₂) → π₁.filter (· ∈ X_t) = gs → π₂.filter (· ∈ X_t) = gs →
      let π := mergeAlongBoundary X_t gs π₁ π₂
      π.Nodup ∧ (∀ z, z ∈ π ↔ z ∈ π₁ ∨ z ∈ π₂) ∧ π₁.Sublist π ∧ π₂.Sublist π ∧
        π.filter (· ∈ X_t) = gs by
    obtain ⟨hnd, hmem, hsub₁, hsub₂, hfil⟩ := this g π₁ π₂ (fun z hz => (hg.2 z).mp hz) hπ₁.1 hπ₂.1
      (fun z hz₁ hzX hz₂ => Finset.disjoint_left.mp hdisj
        (Finset.mem_sdiff.mpr ⟨(hπ₁.2 z).mp hz₁, hzX⟩) ((hπ₂.2 z).mp hz₂)) hfil₁ hfil₂
    exact ⟨⟨hnd, fun z => by simp [hmem z, hπ₁.2, hπ₂.2]⟩, hsub₁, hsub₂, hfil⟩
  intro gs
  induction gs with
  | nil =>
    intro π₁ π₂ _ hnd₁ hnd₂ hd hf₁ hf₂
    exact ⟨hnd₁.append hnd₂ fun z hz₁ hz₂ => hd z hz₁
        (fun hx => List.not_mem_nil (hf₁ ▸ List.mem_filter.mpr ⟨hz₁, decide_eq_true hx⟩)) hz₂,
      fun _ => List.mem_append, List.sublist_append_left _ _, List.sublist_append_right _ _,
      by simp [mergeAlongBoundary, hf₁, hf₂]⟩
  | cons x gs ih =>
    intro π₁ π₂ hgsX hnd₁ hnd₂ hd hf₁ hf₂
    obtain ⟨heq₁, hnot₁, htail₁⟩ := takeWhile_dropWhile_not_mem_decomp hf₁
    obtain ⟨heq₂, hnot₂, htail₂⟩ := takeWhile_dropWhile_not_mem_decomp hf₂
    dsimp only [mergeAlongBoundary]
    set A₁ := π₁.takeWhile (· ∉ X_t)
    set B₁ := (π₁.dropWhile (· ∉ X_t)).tail
    set A₂ := π₂.takeWhile (· ∉ X_t)
    set B₂ := (π₂.dropWhile (· ∉ X_t)).tail
    rw [heq₁, List.nodup_append, List.nodup_cons] at hnd₁
    obtain ⟨hndA₁, ⟨hxB₁, hndB₁⟩, hdisjA₁⟩ := hnd₁
    rw [heq₂, List.nodup_append, List.nodup_cons] at hnd₂
    obtain ⟨hndA₂, ⟨hxB₂, hndB₂⟩, hdisjA₂⟩ := hnd₂
    obtain ⟨ih_nd, ih_mem, ih_sub₁, ih_sub₂, ih_fil⟩ := ih B₁ B₂
      (fun z hz => hgsX z (List.mem_cons_of_mem _ hz)) hndB₁ hndB₂
      (fun z hz₁ hzX hz₂ => hd z (heq₁ ▸ by simp [hz₁]) hzX (heq₂ ▸ by simp [hz₂])) htail₁ htail₂
    have hdA₁ : ∀ z ∈ A₁, z ∉ π₂ := fun z hz => hd z (heq₁ ▸ by simp [hz]) (hnot₁ z hz)
    have hdA₂ : ∀ z ∈ A₂, z ∉ π₁ := fun z hz hz₁ => hd z hz₁ (hnot₂ z hz) (heq₂ ▸ by simp [hz])
    refine ⟨?_, fun z => ?_, ?_, ?_, ?_⟩
    · simp only [List.nodup_append, List.nodup_cons, List.mem_append, List.mem_cons, ih_mem, not_or]
      refine ⟨⟨hndA₁, hndA₂, fun z hz₁ _ hz₂ e => hdA₁ z hz₁ (heq₂ ▸ by simp [e ▸ hz₂])⟩,
        ⟨⟨hxB₁, hxB₂⟩, ih_nd⟩, fun z hz w hw e => ?_⟩
      subst e
      rcases hz with hz | hz <;> rcases hw with rfl | hw | hw
      exacts [hnot₁ _ hz (hgsX _ List.mem_cons_self), hdisjA₁ _ hz _ (.tail _ hw) rfl,
        hdA₁ _ hz (heq₂ ▸ by simp [hw]), hnot₂ _ hz (hgsX _ List.mem_cons_self),
        hdA₂ _ hz (heq₁ ▸ by simp [hw]), hdisjA₂ _ hz _ (.tail _ hw) rfl]
    · rw [heq₁, heq₂]
      simp only [List.mem_append, List.mem_cons, ih_mem]
      exact ⟨by rintro ((h | h) | rfl | h | h) <;> simp_all,
        by rintro ((h | rfl | h) | (h | rfl | h)) <;> simp_all⟩
    · rw [heq₁, List.append_assoc]
      exact List.Sublist.append (.refl A₁)
        ((List.Sublist.cons_cons x ih_sub₁).trans (List.sublist_append_right A₂ _))
    · rw [heq₂, List.append_assoc]
      exact (List.Sublist.append (.refl A₂) (List.Sublist.cons_cons x ih_sub₂)).trans
        (List.sublist_append_right A₁ _)
    · have hfnil {l : List V} (h : ∀ z ∈ l, z ∉ X_t) : l.filter (· ∈ X_t) = [] :=
        List.filter_eq_nil_iff.mpr fun z hz => by simp [h z hz]
      simp [hfnil hnot₁, hfnil hnot₂, hgsX x List.mem_cons_self, ih_fil]

end OrderSurgery

end Cslib.Algorithms.Lean.TreeDecomposition.FeedbackMorse
