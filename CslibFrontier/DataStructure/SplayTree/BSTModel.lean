/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.AccessLemma

/-!
# Pointer-and-Rotation BST Access Model, Touched Subtrees, and Dynamic Optimality

This module formalizes the standard pointer-and-rotation binary search tree (BST) access model of
[SleatorTarjan1985b] and [Wilber1989] directly over Mathlib's `BinaryTree α`, reusing
`Cslib.DataStructure.SearchTree.Ordered`, `Cslib.DataStructure.SearchTree.elements`, and the
zipper structures `Frame`, `plug`, and `Focus` from `Cslib.DataStructure.SplayTree.Basic`.

## Execution models and cost measures

1. **Atomic pointer-and-rotation model (`BSTStep`, `BSTAccess`, `BSTExecution`):** To serve a
   successful access `x ∈ elements t` starting from an ordered tree `t`, a pointer starts at the
   root (`Focus.ofTree? t`) and executes a finite sequence of unit-cost atomic steps: moving to a
   left child (`moveLeft`), right child (`moveRight`), or parent (`moveUp`), or rotating the
   focused node with its parent (`rotateUp`). The pointer must visit `x` during the step sequence
   (`x ∈ touched`). Two natural cost measures are recorded:
   * `stepCost`: `steps.length + 1` per access (one unit for starting at the root plus one per
     atomic pointer move or rotation).
   * `touchedCost`: `touched.card` per access (number of distinct nodes visited by the pointer).
   Every execution satisfies `xs.length ≤ e.touchedCost ≤ e.stepCost`.

2. **Touched-subtree model (`UntouchedPreserved`, `TouchedStep`, `TouchedExecution`):** Abstracting
   the atomic pointer trace, each access chooses an upward-closed connected top subtree `τ`
   (containing the root and the accessed key `x`) in both `t` and `t'`, and restructures only
   within `τ` while leaving every untouched node's subtree (`u ∉ τ`) identical. Every
   `BSTExecution` induces a `TouchedExecution` of cost `e.touchedCost` (`toTouchedExecution`), so
   lower bounds proved for `TouchedExecution` (such as Wilber's first and second lower bounds) hold
   simultaneously for both `touchedCost` and `stepCost` of arbitrary pointer-and-rotation
   executions.

3. **Splay trees as an online BST strategy (`OnlineBSTStrategy`, `splayStrategy`):** Bottom-up
   splaying (`SplayTree.splay`) is compiled explicitly to atomic `BSTStep` sequences (`splaySteps`),
   producing a computable stateless `OnlineBSTStrategy` whose final tree agrees identically with
   `splaySeq` and whose `touchedCost` and `stepCost` lie within explicit constant factors (`1..2`
   and `1..4`) of Sleator–Tarjan's rotation-plus-one access cost `splaySeqCost`.

4. **Dynamic Optimality Conjecture (`IsDynamicallyOptimal`, `DynamicOptimalityConjecture`):**
   States Sleator and Tarjan's conjectural dynamic optimality of splay trees against all offline
   pointer-and-rotation executions up to a universal constant factor and `O(|t₀|)` additive term.

## Main definitions

* `subtreeAt`, `Ancestor`, `IsUpperSet`, `OrderConvex`, `topNode`: BST subtree lookup, ancestry,
  upward-closed subsets, order-convexity, and lowest common ancestor of an order-convex key set.
* `BSTStep`, `Focus.applyStep?`, `runSteps`, `BSTAccess`, `BSTExecution`: atomic
  pointer-and-rotation BST execution model with `stepCost` and `touchedCost`.
* `UntouchedPreserved`, `TouchedStep`, `TouchedExecution`: connected touched-subtree execution
  model.
* `OnlineBSTStrategy`, `splaySteps`, `splayAccess`, `splayStrategy`: online BST strategies and the
  explicit compilation of bottom-up splaying into `BSTStep`s.
* `IsDynamicallyOptimal`, `DynamicOptimalityConjecture`: dynamic optimality predicate and the
  Dynamic Optimality Conjecture for splay trees.

## Main results

* `topNode_eq_some_of_orderConvex`, `topNode_eq_some_of_ancestor`: existence and uniqueness of the
  highest node (`topNode`) of any nonempty order-convex key subset in an ordered BST.
* `BSTExecution.toTouchedExecution`, `BSTExecution.touchedCost_le_stepCost`: every atomic
  pointer-and-rotation execution induces a valid `TouchedExecution` with
  `cost = touchedCost ≤ stepCost`.
* `splayStrategy_finalTree`, `splaySeqCost_le_splayStrategy_touchedCost`,
  `splayStrategy_touchedCost_le`, `splaySeqCost_le_splayStrategy_stepCost`,
  `splayStrategy_stepCost_le`: exact simulation of `SplayTree.splaySeq` by `splayStrategy` with
  explicit constant-factor cost equivalence.

## References

* [SleatorTarjan1985b] Daniel Dominic Sleator and Robert Endre Tarjan,
  *Self-Adjusting Binary Search Trees*, Journal of the ACM 32(3), 1985.
* [Wilber1989] Robert Wilber, *Lower Bounds for Accessing Binary Search Trees with Rotations*,
  SIAM Journal on Computing 18(1), 56–67, 1989 (cited at topic level; journal full text not
  inspected).
-/

public section

namespace Cslib.DataStructure.SplayTree

open Cslib.DataStructure.SearchTree (elements Ordered mem_elements_node)

/-! ### Subtrees, Ancestry, Upper Sets, and Order-Convex `topNode` -/

section TreeStructure

variable {α : Type*} [LinearOrder α]

/-- The subtree of `t` rooted at key `x` (found by BST search), or `.nil` if `x` is not found. -/
@[expose] def subtreeAt (x : α) : BinaryTree α → BinaryTree α
  | .nil => .nil
  | .node a l r =>
      if x < a then subtreeAt x l
      else if a < x then subtreeAt x r
      else .node a l r

@[simp] theorem subtreeAt_nil (x : α) : subtreeAt x (.nil : BinaryTree α) = .nil := rfl

theorem subtreeAt_node_self (a : α) (l r : BinaryTree α) :
    subtreeAt a (.node a l r) = .node a l r := by
  simp [subtreeAt]

theorem subtreeAt_node_of_lt {x a : α} (h : x < a) (l r : BinaryTree α) :
    subtreeAt x (.node a l r) = subtreeAt x l := by
  simp [subtreeAt, h]

theorem subtreeAt_node_of_gt {x a : α} (h : a < x) (l r : BinaryTree α) :
    subtreeAt x (.node a l r) = subtreeAt x r := by
  simp [subtreeAt, lt_asymm h, h]

/-- Every key in `subtreeAt x t` belongs to `elements t`. -/
theorem elements_subtreeAt_subset (x : α) (t : BinaryTree α) :
    elements (subtreeAt x t) ⊆ elements t := by
  induction t with
  | nil => simp [subtreeAt]
  | node a l r ihl ihr =>
    simp only [subtreeAt]
    split_ifs
    · exact ihl.trans fun y hy => mem_elements_node.mpr (.inr (.inl hy))
    · exact ihr.trans fun y hy => mem_elements_node.mpr (.inr (.inr hy))
    · exact Finset.Subset.rfl

/-- `subtreeAt x t` preserves the strict BST invariant `Ordered`. -/
theorem ordered_subtreeAt {t : BinaryTree α} (ht : Ordered t) (x : α) :
    Ordered (subtreeAt x t) := by
  induction t with
  | nil => trivial
  | node a l r ihl ihr =>
    simp only [subtreeAt]
    split_ifs
    · exact ihl ht.1
    · exact ihr ht.2.1
    · exact ht

/-- In an `Ordered` tree, `subtreeAt x t` is nonempty at root `x` iff `x ∈ elements t`. -/
theorem exists_subtreeAt_node {t : BinaryTree α} (ht : Ordered t) {x : α} (hx : x ∈ elements t) :
    ∃ l r, subtreeAt x t = .node x l r := by
  induction t with
  | nil => simp [elements] at hx
  | node a l r ihl ihr =>
    obtain ⟨hl, hr, hla, har⟩ := ht
    rcases lt_trichotomy x a with hxa | rfl | hax
    · rw [subtreeAt_node_of_lt hxa]
      rcases mem_elements_node.mp hx with rfl | hxl | hxr
      · exact (lt_irrefl _ hxa).elim
      · exact ihl hl hxl
      · exact (lt_asymm hxa (har x hxr)).elim
    · exact ⟨l, r, subtreeAt_node_self x l r⟩
    · rw [subtreeAt_node_of_gt hax]
      rcases mem_elements_node.mp hx with rfl | hxl | hxr
      · exact (lt_irrefl _ hax).elim
      · exact (lt_asymm hax (hla x hxl)).elim
      · exact ihr hr hxr

/-- In an `Ordered` tree, `subtreeAt x t = .nil` iff `x ∉ elements t`. -/
theorem subtreeAt_eq_nil_iff {t : BinaryTree α} (ht : Ordered t) (x : α) :
    subtreeAt x t = .nil ↔ x ∉ elements t := by
  constructor
  · intro hnil hx
    obtain ⟨l, r, hnode⟩ := exists_subtreeAt_node ht hx
    simp [hnode] at hnil
  · intro hnot
    induction t with
    | nil => rfl
    | node a l r ihl ihr =>
      simp only [subtreeAt]
      split_ifs with hxa hax
      · exact ihl ht.1 fun h => hnot (mem_elements_node.mpr (.inr (.inl h)))
      · exact ihr ht.2.1 fun h => hnot (mem_elements_node.mpr (.inr (.inr h)))
      · have heq : x = a := le_antisymm (le_of_not_gt hax) (le_of_not_gt hxa)
        exact (hnot (heq ▸ mem_elements_node.mpr (.inl rfl))).elim

/-- In an `Ordered` tree, `x` is the root of `subtreeAt x t` whenever `x ∈ elements t`. -/
theorem mem_elements_subtreeAt_self {t : BinaryTree α} (ht : Ordered t) {x : α}
    (hx : x ∈ elements t) : x ∈ elements (subtreeAt x t) := by
  obtain ⟨l, r, hnode⟩ := exists_subtreeAt_node ht hx
  simp [hnode]

/-- Ancestry relation in a BST: `u` is an ancestor of `v` in `t` iff `v` lies in `subtreeAt u t`.
Note that this requires `u ∈ elements t` (otherwise `subtreeAt u t = .nil`). -/
@[expose] def Ancestor (t : BinaryTree α) (u v : α) : Prop :=
  v ∈ elements (subtreeAt u t)

theorem Ancestor.mem_left {t : BinaryTree α} (ht : Ordered t) {u v : α} (h : Ancestor t u v) :
    u ∈ elements t := by
  by_contra hnot
  have hnil := (subtreeAt_eq_nil_iff ht u).mpr hnot
  simp [Ancestor, hnil, elements] at h

theorem Ancestor.mem_right {t : BinaryTree α} {u v : α} (h : Ancestor t u v) :
    v ∈ elements t :=
  elements_subtreeAt_subset u t h

theorem Ancestor.refl {t : BinaryTree α} (ht : Ordered t) {u : α} (hu : u ∈ elements t) :
    Ancestor t u u :=
  mem_elements_subtreeAt_self ht hu

/-- If `v` lies in `subtreeAt u t`, then searching for `v` inside `subtreeAt u t` yields the same
subtree as searching in `t`. -/
theorem subtreeAt_subtreeAt {t : BinaryTree α} (ht : Ordered t) {u v : α}
    (h : Ancestor t u v) : subtreeAt v (subtreeAt u t) = subtreeAt v t := by
  induction t with
  | nil => simp [Ancestor, elements] at h
  | node a l r ihl ihr =>
    obtain ⟨hl, hr, hla, har⟩ := ht
    rcases lt_trichotomy u a with hua | rfl | hau
    · rw [Ancestor, subtreeAt_node_of_lt hua] at h
      rw [subtreeAt_node_of_lt hua]
      have hva : v < a := hla v (elements_subtreeAt_subset u l h)
      rw [subtreeAt_node_of_lt hva]
      exact ihl hl h
    · rw [subtreeAt_node_self]
    · rw [Ancestor, subtreeAt_node_of_gt hau] at h
      rw [subtreeAt_node_of_gt hau]
      have hav : a < v := har v (elements_subtreeAt_subset u r h)
      rw [subtreeAt_node_of_gt hav]
      exact ihr hr h

theorem Ancestor.trans {t : BinaryTree α} (ht : Ordered t) {u v w : α}
    (huv : Ancestor t u v) (hvw : Ancestor t v w) : Ancestor t u w := by
  have hsub := subtreeAt_subtreeAt ht huv
  exact elements_subtreeAt_subset v (subtreeAt u t) (hsub.symm ▸ hvw)

private theorem numNodes_subtreeAt_lt_of_ne {t : BinaryTree α} (ht : Ordered t) {u v : α}
    (huv : Ancestor t u v) (hne : u ≠ v) :
    (subtreeAt v t).numNodes < (subtreeAt u t).numNodes := by
  obtain ⟨l, r, hnode⟩ := exists_subtreeAt_node ht (huv.mem_left ht)
  have hsub : subtreeAt v (subtreeAt u t) = subtreeAt v t := subtreeAt_subtreeAt ht huv
  rw [← hsub, hnode]
  have hord_u : Ordered (.node u l r) := hnode ▸ ordered_subtreeAt ht u
  rcases lt_trichotomy v u with hvu | rfl | huv_lt
  · rw [subtreeAt_node_of_lt hvu]
    have hcard : (subtreeAt v l).numNodes ≤ l.numNodes := by
      rw [← SearchTree.card_elements (ordered_subtreeAt hord_u.1 v),
        ← SearchTree.card_elements hord_u.1]
      exact Finset.card_le_card (elements_subtreeAt_subset v l)
    simp only [BinaryTree.numNodes]; omega
  · exact (hne rfl).elim
  · rw [subtreeAt_node_of_gt huv_lt]
    have hcard : (subtreeAt v r).numNodes ≤ r.numNodes := by
      rw [← SearchTree.card_elements (ordered_subtreeAt hord_u.2.1 v),
        ← SearchTree.card_elements hord_u.2.1]
      exact Finset.card_le_card (elements_subtreeAt_subset v r)
    simp only [BinaryTree.numNodes]; omega

theorem Ancestor.antisymm {t : BinaryTree α} (ht : Ordered t) {u v : α}
    (huv : Ancestor t u v) (hvu : Ancestor t v u) : u = v := by
  by_contra hne
  have h1 := numNodes_subtreeAt_lt_of_ne ht huv hne
  have h2 := numNodes_subtreeAt_lt_of_ne ht hvu (Ne.symm hne)
  omega

/-- Two ancestors of a common node in an `Ordered` BST are comparable in the ancestor order. -/
theorem ancestor_total_of_common_desc {t : BinaryTree α} (ht : Ordered t) {u v z : α}
    (hu : Ancestor t u z) (hv : Ancestor t v z) :
    Ancestor t u v ∨ Ancestor t v u := by
  induction t with
  | nil => simp [Ancestor, elements] at hu
  | node a l r ihl ihr =>
    obtain ⟨hl, hr, hla, har⟩ := ht
    have ht_node : Ordered (.node a l r) := ⟨hl, hr, hla, har⟩
    rcases lt_trichotomy u a with hua | rfl | hau
    · have hul : Ancestor l u z := by rwa [Ancestor, subtreeAt_node_of_lt hua] at hu
      have hza : z < a := hla z hul.mem_right
      rcases lt_trichotomy v a with hva | rfl | hav
      · have hvl : Ancestor l v z := by rwa [Ancestor, subtreeAt_node_of_lt hva] at hv
        rcases ihl hl hul hvl with huv | hvu
        · exact .inl (by rw [Ancestor, subtreeAt_node_of_lt hua]; exact huv)
        · exact .inr (by rw [Ancestor, subtreeAt_node_of_lt hva]; exact hvu)
      · exact .inr (by
          rw [Ancestor, subtreeAt_node_self]
          exact mem_elements_node.mpr (.inr (.inl (hul.mem_left hl))))
      · have hvr : Ancestor r v z := by rwa [Ancestor, subtreeAt_node_of_gt hav] at hv
        exact (lt_asymm hza (har z hvr.mem_right)).elim
    · exact .inl (by
        rw [Ancestor, subtreeAt_node_self]
        exact hv.mem_left ht_node)
    · have hur : Ancestor r u z := by rwa [Ancestor, subtreeAt_node_of_gt hau] at hu
      have haz : a < z := har z hur.mem_right
      rcases lt_trichotomy v a with hva | rfl | hav
      · have hvl : Ancestor l v z := by rwa [Ancestor, subtreeAt_node_of_lt hva] at hv
        exact (lt_asymm haz (hla z hvl.mem_right)).elim
      · exact .inr (by
          rw [Ancestor, subtreeAt_node_self]
          exact mem_elements_node.mpr (.inr (.inr (hur.mem_left hr))))
      · have hvr : Ancestor r v z := by rwa [Ancestor, subtreeAt_node_of_gt hav] at hv
        rcases ihr hr hur hvr with huv | hvu
        · exact .inl (by rw [Ancestor, subtreeAt_node_of_gt hau]; exact huv)
        · exact .inr (by rw [Ancestor, subtreeAt_node_of_gt hav]; exact hvu)

/-- A subset `τ` of keys is upward-closed in `t` if every ancestor of a key in `τ` is also in
`τ`. -/
@[expose] def IsUpperSet (t : BinaryTree α) (τ : Finset α) : Prop :=
  ∀ u v, Ancestor t u v → v ∈ τ → u ∈ τ

/-- A subset `A` is order-convex in a key set `s` if every key of `s` lying strictly between two
keys of `A` also belongs to `A`. -/
@[expose] def OrderConvex (s A : Finset α) : Prop :=
  ∀ a ∈ A, ∀ c ∈ A, ∀ b ∈ s, a < b → b < c → b ∈ A

/-- Every subtree of an `Ordered` BST has an order-convex element set inside `elements t`. -/
theorem orderConvex_elements_subtreeAt {t : BinaryTree α} (ht : Ordered t) (x : α) :
    OrderConvex (elements t) (elements (subtreeAt x t)) := by
  induction t with
  | nil => intro a ha; simp [elements] at ha
  | node d l r ihl ihr =>
    obtain ⟨hl, hr, hld, hdr⟩ := ht
    intro a ha c hc b hb hab hbc
    rcases lt_trichotomy x d with hxd | rfl | hdx
    · rw [subtreeAt_node_of_lt hxd] at ha hc ⊢
      have hcd : c < d := hld c (elements_subtreeAt_subset x l hc)
      have hbd : b < d := lt_trans hbc hcd
      have hbl : b ∈ elements l := by
        rcases mem_elements_node.mp hb with rfl | hbl | hbr
        · exact (lt_irrefl _ hbd).elim
        · exact hbl
        · exact (lt_asymm hbd (hdr b hbr)).elim
      exact ihl hl a ha c hc b hbl hab hbc
    · rw [subtreeAt_node_self]; exact hb
    · rw [subtreeAt_node_of_gt hdx] at ha hc ⊢
      have hda : d < a := hdr a (elements_subtreeAt_subset x r ha)
      have hdb : d < b := lt_trans hda hab
      have hbr : b ∈ elements r := by
        rcases mem_elements_node.mp hb with rfl | hbl | hbr
        · exact (lt_irrefl _ hdb).elim
        · exact (lt_asymm hdb (hld b hbl)).elim
        · exact hbr
      exact ihr hr a ha c hc b hbr hab hbc

/-- Highest (closest-to-root) node of `t` whose key lies in `A`. On an `Ordered` tree and an
order-convex nonempty subset `A ⊆ elements t`, this is the unique lowest common ancestor of `A`. -/
@[expose] def topNode (A : Finset α) : BinaryTree α → Option α
  | .nil => none
  | .node a l r => if a ∈ A then some a else (topNode A l).or (topNode A r)

/-- If `A` is disjoint from `elements t`, `topNode A t = none`. -/
private theorem topNode_eq_none_of_disjoint {A : Finset α} {t : BinaryTree α}
    (hdisj : Disjoint A (elements t)) : topNode A t = none := by
  induction t with
  | nil => rfl
  | node a l r ihl ihr =>
    have ha : a ∉ A := fun h =>
      Finset.disjoint_left.mp hdisj h (mem_elements_node.mpr (.inl rfl))
    have hl : Disjoint A (elements l) :=
      Finset.disjoint_left.mpr fun y hy hyl =>
        Finset.disjoint_left.mp hdisj hy (mem_elements_node.mpr (.inr (.inl hyl)))
    have hr : Disjoint A (elements r) :=
      Finset.disjoint_left.mpr fun y hy hyr =>
        Finset.disjoint_left.mp hdisj hy (mem_elements_node.mpr (.inr (.inr hyr)))
    simp [topNode, ha, ihl hl, ihr hr]

/-- In an `Ordered` BST, any nonempty order-convex subset `A ⊆ elements t` has a unique highest
node `v ∈ A` (`topNode A t = some v`), which is an ancestor of every key in `A`. -/
theorem topNode_eq_some_of_orderConvex {t : BinaryTree α} (ht : Ordered t) {A : Finset α}
    (hsub : A ⊆ elements t) (hne : A.Nonempty) (hconv : OrderConvex (elements t) A) :
    ∃ v ∈ A, topNode A t = some v ∧ ∀ y ∈ A, Ancestor t v y := by
  induction t with
  | nil =>
    obtain ⟨x, hx⟩ := hne
    exact absurd (hsub hx) (by simp [elements])
  | node a l r ihl ihr =>
    obtain ⟨hl, hr, hla, har⟩ := ht
    by_cases ha : a ∈ A
    · refine ⟨a, ha, by simp [topNode, ha], fun y hy => ?_⟩
      rw [Ancestor, subtreeAt_node_self]
      exact hsub hy
    · have hnotboth : ¬ ((∃ x ∈ A, x ∈ elements l) ∧ (∃ z ∈ A, z ∈ elements r)) := by
        rintro ⟨⟨x, hxA, hxl⟩, ⟨z, hzA, hzr⟩⟩
        exact ha (hconv x hxA z hzA a (mem_elements_node.mpr (.inl rfl)) (hla x hxl) (har z hzr))
      obtain ⟨w, hwA⟩ := hne
      rcases mem_elements_node.mp (hsub hwA) with rfl | hwl | hwr
      · exact (ha hwA).elim
      · have hsub_l : A ⊆ elements l := fun y hy => by
          rcases mem_elements_node.mp (hsub hy) with rfl | hyl | hyr
          · exact (ha hy).elim
          · exact hyl
          · exact (hnotboth ⟨⟨w, hwA, hwl⟩, ⟨y, hy, hyr⟩⟩).elim
        have hconv_l : OrderConvex (elements l) A := fun u hu v hv b hb =>
          hconv u hu v hv b (mem_elements_node.mpr (.inr (.inl hb)))
        obtain ⟨v, hvA, hvtop, hvanc⟩ := ihl hl hsub_l hconv_l
        have hva : v < a := hla v (hsub_l hvA)
        refine ⟨v, hvA, by simp [topNode, ha, hvtop], fun y hy => ?_⟩
        rw [Ancestor, subtreeAt_node_of_lt hva]
        exact hvanc y hy
      · have hsub_r : A ⊆ elements r := fun y hy => by
          rcases mem_elements_node.mp (hsub hy) with rfl | hyl | hyr
          · exact (ha hy).elim
          · exact (hnotboth ⟨⟨y, hy, hyl⟩, ⟨w, hwA, hwr⟩⟩).elim
          · exact hyr
        have hdisj_l : Disjoint A (elements l) :=
          Finset.disjoint_left.mpr fun y hy hyl => hnotboth ⟨⟨y, hy, hyl⟩, ⟨w, hwA, hwr⟩⟩
        have hconv_r : OrderConvex (elements r) A := fun u hu v hv b hb =>
          hconv u hu v hv b (mem_elements_node.mpr (.inr (.inr hb)))
        obtain ⟨v, hvA, hvtop, hvanc⟩ := ihr hr hsub_r hconv_r
        have hav : a < v := har v (hsub_r hvA)
        refine ⟨v, hvA, by simp [topNode, ha, topNode_eq_none_of_disjoint hdisj_l, hvtop],
          fun y hy => ?_⟩
        rw [Ancestor, subtreeAt_node_of_gt hav]
        exact hvanc y hy

/-- Uniqueness characterization of `topNode`: if `v ∈ A` is an ancestor of every key of `A` in an
`Ordered` BST `t`, then `topNode A t = some v`. -/
theorem topNode_eq_some_of_ancestor {t : BinaryTree α} (ht : Ordered t) {A : Finset α}
    {v : α} (hvA : v ∈ A) (hanc : ∀ y ∈ A, Ancestor t v y) :
    topNode A t = some v := by
  induction t with
  | nil =>
    have hmem := (hanc v hvA).mem_right
    simp [elements] at hmem
  | node a l r ihl ihr =>
    obtain ⟨hl, hr, hla, har⟩ := ht
    rcases lt_trichotomy v a with hva | rfl | hav
    · have hsub_l : A ⊆ elements l := fun y hy => by
        have h := hanc y hy
        rw [Ancestor, subtreeAt_node_of_lt hva] at h
        exact elements_subtreeAt_subset v l h
      have ha_not : a ∉ A := fun ha => lt_irrefl a (hla a (hsub_l ha))
      have htop_l : topNode A l = some v := ihl hl fun y hy => by
        have h := hanc y hy
        rwa [Ancestor, subtreeAt_node_of_lt hva] at h
      simp [topNode, ha_not, htop_l]
    · simp [topNode, hvA]
    · have hsub_r : A ⊆ elements r := fun y hy => by
        have h := hanc y hy
        rw [Ancestor, subtreeAt_node_of_gt hav] at h
        exact elements_subtreeAt_subset v r h
      have ha_not : a ∉ A := fun ha => lt_irrefl a (har a (hsub_r ha))
      have hdisj_l : Disjoint A (elements l) :=
        Finset.disjoint_left.mpr fun y hy hyl => lt_asymm (hla y hyl) (har y (hsub_r hy))
      have htop_r : topNode A r = some v := ihr hr fun y hy => by
        have h := hanc y hy
        rwa [Ancestor, subtreeAt_node_of_gt hav] at h
      simp [topNode, ha_not, topNode_eq_none_of_disjoint hdisj_l, htop_r]

end TreeStructure

/-! ### Zipper-Context Keys and Subtree Invariance under `plug` -/

section ContextHelpers

variable {α : Type*} [LinearOrder α]

/-- The finite set of ancestor keys stored in a zipper context `ctx`. -/
private def ctxKeys : List (Frame α) → Finset α
  | [] => ∅
  | .left p _ :: ctx => Insert.insert p (ctxKeys ctx)
  | .right _ p :: ctx => Insert.insert p (ctxKeys ctx)

omit [LinearOrder α] in
@[simp] private theorem ctxKeys_nil [LinearOrder α] : ctxKeys ([] : List (Frame α)) = ∅ := rfl

@[simp] private theorem ctxKeys_left (p : α) (r : BinaryTree α) (ctx : List (Frame α)) :
    ctxKeys (.left p r :: ctx) = Insert.insert p (ctxKeys ctx) := rfl

@[simp] private theorem ctxKeys_right (l : BinaryTree α) (p : α) (ctx : List (Frame α)) :
    ctxKeys (.right l p :: ctx) = Insert.insert p (ctxKeys ctx) := rfl

private theorem elements_subset_elements_plug (t : BinaryTree α) (ctx : List (Frame α)) :
    elements t ⊆ elements (plug t ctx) := by
  induction ctx generalizing t with
  | nil => exact Finset.Subset.rfl
  | cons f ctx ih =>
    cases f with
    | left p r => exact fun y hy => ih (.node p t r) (mem_elements_node.mpr (.inr (.inl hy)))
    | right l p => exact fun y hy => ih (.node p l t) (mem_elements_node.mpr (.inr (.inr hy)))

private theorem ctxKeys_subset_elements_plug (t : BinaryTree α) (ctx : List (Frame α)) :
    ctxKeys ctx ⊆ elements (plug t ctx) := by
  induction ctx generalizing t with
  | nil => simp
  | cons f ctx ih =>
    cases f with
    | left p r =>
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact elements_subset_elements_plug (.node k t r) ctx (mem_elements_node.mpr (.inl rfl))
      · exact ih (.node p t r) hk
    | right l p =>
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact elements_subset_elements_plug (.node k l t) ctx (mem_elements_node.mpr (.inl rfl))
      · exact ih (.node p l t) hk

/-- For any key `u ∈ elements t` inside an `Ordered` plugged tree, `subtreeAt u (plug t ctx)`
agrees with `subtreeAt u t`. -/
private theorem subtreeAt_plug_of_mem {t : BinaryTree α} {ctx : List (Frame α)}
    (ho : Ordered (plug t ctx)) {u : α} (hu : u ∈ elements t) :
    subtreeAt u (plug t ctx) = subtreeAt u t := by
  induction ctx generalizing t with
  | nil => rfl
  | cons f ctx ih =>
    cases f with
    | left p r =>
      have hord : Ordered (.node p t r) := ordered_of_ordered_plug ho
      rw [plug_left, ih ho (mem_elements_node.mpr (.inr (.inl hu))),
        subtreeAt_node_of_lt (hord.2.2.1 u hu)]
    | right l p =>
      have hord : Ordered (.node p l t) := ordered_of_ordered_plug ho
      rw [plug_right, ih ho (mem_elements_node.mpr (.inr (.inr hu))),
        subtreeAt_node_of_gt (hord.2.2.2 u hu)]

/-- Every ancestor of a key in `t` inside `plug t ctx` belongs either to `elements t` or to
`ctxKeys ctx`. -/
private theorem ancestor_plug_mem_elements_or_ctxKeys {t : BinaryTree α} {ctx : List (Frame α)}
    (ho : Ordered (plug t ctx)) {u v : α} (hv : v ∈ elements t) (hanc : Ancestor (plug t ctx) u v) :
    u ∈ elements t ∨ u ∈ ctxKeys ctx := by
  induction ctx generalizing t with
  | nil => exact .inl (hanc.mem_left ho)
  | cons f ctx ih =>
    cases f with
    | left p r =>
      have hord : Ordered (.node p t r) := ordered_of_ordered_plug ho
      rcases ih ho (mem_elements_node.mpr (.inr (.inl hv))) hanc with hu_node | hu_ctx
      · rcases mem_elements_node.mp hu_node with rfl | hut | hur
        · exact .inr (Finset.mem_insert_self u _)
        · exact .inl hut
        · have hsub := subtreeAt_plug_of_mem (t := .node p t r) (ctx := ctx) ho hu_node
          rw [Ancestor, plug_left, hsub, subtreeAt_node_of_gt (hord.2.2.2 u hur)] at hanc
          have hv_r : v ∈ elements r := elements_subtreeAt_subset u r hanc
          exact (lt_asymm (hord.2.2.1 v hv) (hord.2.2.2 v hv_r)).elim
      · exact .inr (Finset.mem_insert_of_mem hu_ctx)
    | right l p =>
      have hord : Ordered (.node p l t) := ordered_of_ordered_plug ho
      rcases ih ho (mem_elements_node.mpr (.inr (.inr hv))) hanc with hu_node | hu_ctx
      · rcases mem_elements_node.mp hu_node with rfl | hul | hut
        · exact .inr (Finset.mem_insert_self u _)
        · have hsub := subtreeAt_plug_of_mem (t := .node p l t) (ctx := ctx) ho hu_node
          rw [Ancestor, plug_right, hsub, subtreeAt_node_of_lt (hord.2.2.1 u hul)] at hanc
          have hv_l : v ∈ elements l := elements_subtreeAt_subset u l hanc
          exact (lt_asymm (hord.2.2.1 v hv_l) (hord.2.2.2 v hv)).elim
        · exact .inl hut
      · exact .inr (Finset.mem_insert_of_mem hu_ctx)

/-- Replacing a subtree `t₁` by `t₂` with the same elements inside a context `ctx` leaves
`subtreeAt u` unchanged for every key `u` outside `elements t₁ ∪ ctxKeys ctx`. -/
private theorem subtreeAt_plug_congr_of_notMem {t₁ t₂ : BinaryTree α} {ctx : List (Frame α)}
    (he : elements t₁ = elements t₂)
    (ho₁ : Ordered (plug t₁ ctx)) (ho₂ : Ordered (plug t₂ ctx))
    {u : α} (hu₁ : u ∉ elements t₁) (huc : u ∉ ctxKeys ctx) :
    subtreeAt u (plug t₁ ctx) = subtreeAt u (plug t₂ ctx) := by
  induction ctx generalizing t₁ t₂ with
  | nil =>
    simp only [plug_nil] at ho₁ ho₂ ⊢
    rw [(subtreeAt_eq_nil_iff ho₁ u).mpr hu₁, (subtreeAt_eq_nil_iff ho₂ u).mpr (he ▸ hu₁)]
  | cons f ctx ih =>
    cases f with
    | left p r =>
      have hup : u ≠ p := fun h => huc (by subst h; exact Finset.mem_insert_self u _)
      have huc' : u ∉ ctxKeys ctx := fun h => huc (Finset.mem_insert_of_mem h)
      by_cases hur : u ∈ elements r
      · have h1 := subtreeAt_plug_of_mem (t := .node p t₁ r) (ctx := ctx) ho₁
          (mem_elements_node.mpr (.inr (.inr hur)))
        have h2 := subtreeAt_plug_of_mem (t := .node p t₂ r) (ctx := ctx) ho₂
          (mem_elements_node.mpr (.inr (.inr hur)))
        have hord₁ : Ordered (.node p t₁ r) := ordered_of_ordered_plug ho₁
        rw [plug_left, plug_left, h1, h2, subtreeAt_node_of_gt (hord₁.2.2.2 u hur),
          subtreeAt_node_of_gt (hord₁.2.2.2 u hur)]
      · have hun : u ∉ elements (.node p t₁ r) := by
          simp [mem_elements_node, hup, hu₁, hur]
        exact ih (by simp [elements, he]) ho₁ ho₂ hun huc'
    | right l p =>
      have hup : u ≠ p := fun h => huc (by subst h; exact Finset.mem_insert_self u _)
      have huc' : u ∉ ctxKeys ctx := fun h => huc (Finset.mem_insert_of_mem h)
      by_cases hul : u ∈ elements l
      · have h1 := subtreeAt_plug_of_mem (t := .node p l t₁) (ctx := ctx) ho₁
          (mem_elements_node.mpr (.inr (.inl hul)))
        have h2 := subtreeAt_plug_of_mem (t := .node p l t₂) (ctx := ctx) ho₂
          (mem_elements_node.mpr (.inr (.inl hul)))
        have hord₁ : Ordered (.node p l t₁) := ordered_of_ordered_plug ho₁
        rw [plug_right, plug_right, h1, h2, subtreeAt_node_of_lt (hord₁.2.2.1 u hul),
          subtreeAt_node_of_lt (hord₁.2.2.1 u hul)]
      · have hun : u ∉ elements (.node p l t₁) := by
          simp [mem_elements_node, hup, hul, hu₁]
        exact ih (by simp [elements, he]) ho₁ ho₂ hun huc'

end ContextHelpers

/-! ### Atomic Pointer-and-Rotation BST Model and Touched-Subtree Model -/

section BSTModel

variable {α : Type*}

/-- Atomic unit-cost steps of a pointer-and-rotation BST machine ([SleatorTarjan1985b],
[Wilber1989]): move the pointer to its left child, right child, or parent, or rotate the focused
node with its parent (keeping the pointer on the rotated node). -/
inductive BSTStep : Type
  /-- Move the pointer to the left child of the focused node. -/
  | moveLeft
  /-- Move the pointer to the right child of the focused node. -/
  | moveRight
  /-- Move the pointer to the parent of the focused node. -/
  | moveUp
  /-- Rotate the edge between the focused node and its parent, keeping the pointer on the focused
  node. -/
  | rotateUp
  deriving DecidableEq, Repr

/-- Initialize a focus at the root of a non-empty `BinaryTree α`. -/
@[expose] def Focus.ofTree? : BinaryTree α → Option (Focus α)
  | .nil => none
  | .node a l r => some ⟨a, l, r, []⟩

theorem Focus.toTree_ofTree? {t : BinaryTree α} {f : Focus α}
    (h : Focus.ofTree? t = some f) : f.toTree = t := by
  cases t with
  | nil => simp [Focus.ofTree?] at h
  | node a l r =>
    simp only [Focus.ofTree?, Option.some.injEq] at h
    subst h; rfl

/-- Apply a single atomic `BSTStep` to a `Focus α`, returning `none` if the step is inapplicable
(e.g., moving into an empty child or moving/rotating above the root). -/
@[expose] def Focus.applyStep? (f : Focus α) : BSTStep → Option (Focus α)
  | .moveLeft =>
      match f.leftSub with
      | .nil => none
      | .node a l r => some ⟨a, l, r, .left f.key f.rightSub :: f.ctx⟩
  | .moveRight =>
      match f.rightSub with
      | .nil => none
      | .node a l r => some ⟨a, l, r, .right f.leftSub f.key :: f.ctx⟩
  | .moveUp =>
      match f.ctx with
      | [] => none
      | .left p r :: ctx => some ⟨p, f.sub, r, ctx⟩
      | .right l p :: ctx => some ⟨p, l, f.sub, ctx⟩
  | .rotateUp =>
      match f.ctx with
      | [] => none
      | .left p r :: ctx => some ⟨f.key, f.leftSub, .node p f.rightSub r, ctx⟩
      | .right l p :: ctx => some ⟨f.key, .node p l f.leftSub, f.rightSub, ctx⟩

/-- Execute a sequence of atomic `BSTStep`s from `(f, touched)`, recording every key visited by
the pointer in `touched`. -/
@[expose] def runSteps [DecidableEq α] (f : Focus α) (touched : Finset α) :
    List BSTStep → Option (Focus α × Finset α)
  | [] => some (f, touched)
  | s :: ss =>
      match f.applyStep? s with
      | none => none
      | some f' => runSteps f' (Insert.insert f'.key touched) ss

@[simp] theorem runSteps_nil [DecidableEq α] (f : Focus α) (touched : Finset α) :
    runSteps f touched [] = some (f, touched) := rfl

theorem runSteps_append [DecidableEq α] {f f₁ f₂ : Focus α} {τ τ₁ τ₂ : Finset α}
    {s₁ s₂ : List BSTStep}
    (h₁ : runSteps f τ s₁ = some (f₁, τ₁)) (h₂ : runSteps f₁ τ₁ s₂ = some (f₂, τ₂)) :
    runSteps f τ (s₁ ++ s₂) = some (f₂, τ₂) := by
  induction s₁ generalizing f τ with
  | nil =>
    simp only [runSteps_nil, Option.some.injEq, Prod.mk.injEq] at h₁
    obtain ⟨rfl, rfl⟩ := h₁
    exact h₂
  | cons s ss ih =>
    simp only [runSteps, List.cons_append] at h₁ ⊢
    cases hstep : f.applyStep? s with
    | none => simp [hstep] at h₁
    | some f' =>
      simp only [hstep] at h₁
      exact ih h₁

/-- The touched set only grows during `runSteps`, by at most one node per atomic step. -/
theorem runSteps_subset_and_card [DecidableEq α] {f f' : Focus α} {τ τ' : Finset α}
    {steps : List BSTStep} (h : runSteps f τ steps = some (f', τ')) :
    τ ⊆ τ' ∧ τ'.card ≤ τ.card + steps.length := by
  induction steps generalizing f τ with
  | nil =>
    simp only [runSteps_nil, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Finset.Subset.rfl, by simp⟩
  | cons s ss ih =>
    simp only [runSteps] at h
    cases hstep : f.applyStep? s with
    | none => simp [hstep] at h
    | some f₁ =>
      simp only [hstep] at h
      obtain ⟨hsub, hcard⟩ := ih h
      have hsub' : τ ⊆ τ' := (Finset.subset_insert f₁.key τ).trans hsub
      have hcard_ins : (Insert.insert f₁.key τ).card ≤ τ.card + 1 := Finset.card_insert_le _ _
      exact ⟨hsub', by simp only [List.length_cons]; omega⟩

variable [LinearOrder α]

/-- Touched-subtree preservation invariant between an initial BST `t` and a restructured BST `t'`
with touched key set `τ`: the key set is unchanged, `τ` is upward-closed in both `t` and `t'`, and
every untouched key (`u ∉ τ`) retains its exact subtree. -/
structure UntouchedPreserved (t t' : BinaryTree α) (τ : Finset α) : Prop where
  /-- Restructuring preserves the stored set of keys. -/
  elements_eq : elements t' = elements t
  /-- Every touched key belongs to the tree. -/
  touched_subset : τ ⊆ elements t
  /-- `τ` is upward-closed (connected to the root) in `t`. -/
  upper_before : IsUpperSet t τ
  /-- `τ` is upward-closed (connected to the root) in `t'`. -/
  upper_after : IsUpperSet t' τ
  /-- Every untouched node retains its exact subtree. -/
  subtree_eq : ∀ u ∈ elements t, u ∉ τ → subtreeAt u t' = subtreeAt u t

private theorem applyStep?_preserves_ordered_and_untouched {t : BinaryTree α} (ht : Ordered t)
    {f f' : Focus α} {s : BSTStep} {τ : Finset α}
    (hstep : f.applyStep? s = some f')
    (hord : Ordered f.toTree)
    (hinv : UntouchedPreserved t f.toTree τ)
    (hfkey : f.key ∈ τ) (hfctx : ctxKeys f.ctx ⊆ τ) :
    Ordered f'.toTree ∧
      UntouchedPreserved t f'.toTree (Insert.insert f'.key τ) ∧
      f'.key ∈ Insert.insert f'.key τ ∧
      ctxKeys f'.ctx ⊆ Insert.insert f'.key τ := by
  have hmoveChild : ∀ (a : α) (l r : BinaryTree α) (ctx' : List (Frame α)),
      (⟨a, l, r, ctx'⟩ : Focus α).toTree = f.toTree →
      ctxKeys ctx' ⊆ Insert.insert a τ →
      Ordered (⟨a, l, r, ctx'⟩ : Focus α).toTree ∧
        UntouchedPreserved t (⟨a, l, r, ctx'⟩ : Focus α).toTree (Insert.insert a τ) ∧
        a ∈ Insert.insert a τ ∧ ctxKeys ctx' ⊆ Insert.insert a τ := by
    intro a l r ctx' htree hctx_sub
    have ha_mem : a ∈ elements f.toTree := by
      rw [← htree]
      exact elements_subset_elements_plug (.node a l r) _ (mem_elements_node.mpr (.inl rfl))
    have ha_t : a ∈ elements t := hinv.elements_eq ▸ ha_mem
    have hupper_after : IsUpperSet f.toTree (Insert.insert a τ) := by
      intro u v huv hv
      rcases Finset.mem_insert.mp hv with hva | hv
      · rw [hva] at huv
        by_cases hua : u = a
        · exact hua ▸ Finset.mem_insert_self a τ
        · rw [← htree] at huv hord
          rcases ancestor_plug_mem_elements_or_ctxKeys (t := .node a l r)
              (ctx := ctx') hord (mem_elements_node.mpr (.inl rfl)) huv with hu_sub | hu_ctx
          · have hsub_eq := subtreeAt_plug_of_mem (t := .node a l r) (ctx := ctx') hord hu_sub
            have hord_a : Ordered (.node a l r) := ordered_of_ordered_plug hord
            rcases mem_elements_node.mp hu_sub with rfl | hul | hur
            · exact (hua rfl).elim
            · rw [Ancestor, Focus.toTree, Focus.sub, hsub_eq,
                subtreeAt_node_of_lt (hord_a.2.2.1 u hul)] at huv
              exact (lt_irrefl a (hord_a.2.2.1 a (elements_subtreeAt_subset u l huv))).elim
            · rw [Ancestor, Focus.toTree, Focus.sub, hsub_eq,
                subtreeAt_node_of_gt (hord_a.2.2.2 u hur)] at huv
              exact (lt_irrefl a (hord_a.2.2.2 a (elements_subtreeAt_subset u r huv))).elim
          · exact hctx_sub hu_ctx
      · exact Finset.mem_insert_of_mem (hinv.upper_after u v huv hv)
    have hupper_before : IsUpperSet t (Insert.insert a τ) := by
      intro u v huv hv
      rcases Finset.mem_insert.mp hv with hva | hv
      · rw [hva] at huv
        by_cases huτ : u ∈ τ
        · exact Finset.mem_insert_of_mem huτ
        · have hu_t : u ∈ elements t := huv.mem_left ht
          have hsub_eq := hinv.subtree_eq u hu_t huτ
          have huv' : Ancestor f.toTree u a := by rw [Ancestor, hsub_eq]; exact huv
          exact hupper_after u a huv' (Finset.mem_insert_self a τ)
      · exact Finset.mem_insert_of_mem (hinv.upper_before u v huv hv)
    refine ⟨htree.symm ▸ hord, ⟨htree.symm ▸ hinv.elements_eq,
      Finset.insert_subset ha_t hinv.touched_subset, hupper_before,
      htree.symm ▸ hupper_after, fun u hu hnot => ?_⟩,
      Finset.mem_insert_self a τ, hctx_sub⟩
    exact htree.symm ▸ hinv.subtree_eq u hu (fun h => hnot (Finset.mem_insert_of_mem h))
  cases s with
  | moveLeft =>
    simp only [Focus.applyStep?] at hstep
    cases hl : f.leftSub with
    | nil => simp [hl] at hstep
    | node a l r =>
      simp only [hl, Option.some.injEq] at hstep; subst hstep
      exact hmoveChild a l r (.left f.key f.rightSub :: f.ctx)
        (by simp [Focus.toTree, Focus.sub, hl])
        (fun k hk => (Finset.mem_insert.mp hk).elim (fun h => h ▸ Finset.mem_insert_of_mem hfkey)
          (fun h => Finset.mem_insert_of_mem (hfctx h)))
  | moveRight =>
    simp only [Focus.applyStep?] at hstep
    cases hr : f.rightSub with
    | nil => simp [hr] at hstep
    | node a l r =>
      simp only [hr, Option.some.injEq] at hstep; subst hstep
      exact hmoveChild a l r (.right f.leftSub f.key :: f.ctx)
        (by simp [Focus.toTree, Focus.sub, hr])
        (fun k hk => (Finset.mem_insert.mp hk).elim (fun h => h ▸ Finset.mem_insert_of_mem hfkey)
          (fun h => Finset.mem_insert_of_mem (hfctx h)))
  | moveUp =>
    simp only [Focus.applyStep?] at hstep
    cases hctx : f.ctx with
    | nil => simp [hctx] at hstep
    | cons fr ctx' =>
      cases fr with
      | left p r =>
        simp only [hctx, Option.some.injEq] at hstep; subst hstep
        have hpτ : p ∈ τ := hfctx (hctx ▸ Finset.mem_insert_self p _)
        have htree : (⟨p, f.sub, r, ctx'⟩ : Focus α).toTree = f.toTree := by
          simp [Focus.toTree, Focus.sub, hctx]
        have hins : Insert.insert p τ = τ := Finset.insert_eq_of_mem hpτ
        have hctx' : ctxKeys ctx' ⊆ τ := fun k hk =>
          hfctx (hctx ▸ Finset.mem_insert_of_mem hk)
        exact ⟨htree.symm ▸ hord, hins.symm ▸ htree.symm ▸ hinv, hins.symm ▸ hpτ, hins.symm ▸ hctx'⟩
      | right l p =>
        simp only [hctx, Option.some.injEq] at hstep; subst hstep
        have hpτ : p ∈ τ := hfctx (hctx ▸ Finset.mem_insert_self p _)
        have htree : (⟨p, l, f.sub, ctx'⟩ : Focus α).toTree = f.toTree := by
          simp [Focus.toTree, Focus.sub, hctx]
        have hins : Insert.insert p τ = τ := Finset.insert_eq_of_mem hpτ
        have hctx' : ctxKeys ctx' ⊆ τ := fun k hk =>
          hfctx (hctx ▸ Finset.mem_insert_of_mem hk)
        exact ⟨htree.symm ▸ hord, hins.symm ▸ htree.symm ▸ hinv, hins.symm ▸ hpτ, hins.symm ▸ hctx'⟩
  | rotateUp =>
    simp only [Focus.applyStep?] at hstep
    cases hctx : f.ctx with
    | nil => simp [hctx] at hstep
    | cons fr ctx' =>
      cases fr with
      | left p r =>
        simp only [hctx, Option.some.injEq] at hstep; subst hstep
        have hpτ : p ∈ τ := hfctx (hctx ▸ Finset.mem_insert_self p _)
        have hctx' : ctxKeys ctx' ⊆ τ := fun k hk =>
          hfctx (hctx ▸ Finset.mem_insert_of_mem hk)
        have hins : Insert.insert f.key τ = τ := Finset.insert_eq_of_mem hfkey
        set t₁ : BinaryTree α := .node p (.node f.key f.leftSub f.rightSub) r
        set t₂ : BinaryTree α := .node f.key f.leftSub (.node p f.rightSub r)
        have hf_eq : f.toTree = plug t₁ ctx' := by simp [Focus.toTree, Focus.sub, hctx, t₁]
        have hf'_eq : (⟨f.key, f.leftSub, .node p f.rightSub r, ctx'⟩ : Focus α).toTree =
            plug t₂ ctx' := rfl
        have he_local : elements t₁ = elements t₂ := by
          simp only [t₁, t₂, elements, Finset.union_insert, Finset.insert_union, Finset.union_assoc,
            Finset.insert_comm p f.key]
        have he_tree : elements (plug t₂ ctx') = elements (plug t₁ ctx') :=
          elements_plug_congr ctx' he_local.symm
        have hord_local : Ordered t₁ → Ordered t₂ := fun h => by
          obtain ⟨⟨hA, hB, hAx, hxB⟩, hC, hxp, hpC⟩ := h
          have hxp' : f.key < p := hxp f.key (mem_elements_node.mpr (.inl rfl))
          refine ⟨hA, ⟨hB, hC, fun y hy => hxp y (mem_elements_node.mpr (.inr (.inr hy))), hpC⟩,
            hAx, fun y hy => ?_⟩
          rcases mem_elements_node.mp hy with rfl | hy | hy
          exacts [hxp', hxB y hy, lt_trans hxp' (hpC y hy)]
        have hord' : Ordered (plug t₂ ctx') :=
          ordered_plug_congr ctx' he_local hord_local (hf_eq ▸ hord)
        have hsub_untouched :
            ∀ u, u ∉ τ → subtreeAt u (plug t₂ ctx') = subtreeAt u (plug t₁ ctx') :=
          fun u huτ => by
            have huc' : u ∉ ctxKeys ctx' := fun h => huτ (hctx' h)
            by_cases hut₁ : u ∈ elements t₁
            · have hup : u ≠ p := fun h => huτ (h ▸ hpτ)
              have hux : u ≠ f.key := fun h => huτ (h ▸ hfkey)
              have h1 := subtreeAt_plug_of_mem (hf_eq ▸ hord) hut₁
              have h2 := subtreeAt_plug_of_mem hord' (he_local ▸ hut₁)
              rw [h1, h2]
              have hord₁ : Ordered t₁ := ordered_of_ordered_plug (hf_eq ▸ hord)
              have hord₂ : Ordered t₂ := ordered_of_ordered_plug hord'
              rcases mem_elements_node.mp hut₁ with rfl | hux_mem | huC
              · exact (hup rfl).elim
              · rcases mem_elements_node.mp hux_mem with rfl | huA | huB
                · exact (hux rfl).elim
                · have hux_lt : u < f.key := hord₁.1.2.2.1 u huA
                  have hup_lt : u < p := hord₁.2.2.1 u hux_mem
                  simp [t₁, t₂, subtreeAt_node_of_lt hup_lt, subtreeAt_node_of_lt hux_lt]
                · have hxu_lt : f.key < u := hord₁.1.2.2.2 u huB
                  have hup_lt : u < p := hord₁.2.2.1 u hux_mem
                  simp [t₁, t₂, subtreeAt_node_of_lt hup_lt, subtreeAt_node_of_gt hxu_lt]
              · have hpu_lt : p < u := hord₁.2.2.2 u huC
                have hxu_lt : f.key < u := hord₂.2.2.2 u (mem_elements_node.mpr (.inr (.inr huC)))
                simp [t₁, t₂, subtreeAt_node_of_gt hpu_lt, subtreeAt_node_of_gt hxu_lt]
            · exact (subtreeAt_plug_congr_of_notMem he_local (hf_eq ▸ hord) hord' hut₁ huc').symm
        have hupper_after : IsUpperSet (plug t₂ ctx') τ := by
          intro u v huv hv
          by_contra huτ
          have hsub_eq := hsub_untouched u huτ
          have huv₁ : Ancestor f.toTree u v := by
            rw [hf_eq, Ancestor, ← hsub_eq]; exact huv
          exact huτ (hinv.upper_after u v huv₁ hv)
        refine ⟨hf'_eq.symm ▸ hord', hins.symm ▸ ⟨?_, hinv.touched_subset, hinv.upper_before,
          hf'_eq.symm ▸ hupper_after, fun u hu huτ => ?_⟩, hins.symm ▸ hfkey, hins.symm ▸ hctx'⟩
        · rw [hf'_eq, he_tree, ← hf_eq, hinv.elements_eq]
        · rw [hf'_eq, hsub_untouched u huτ, ← hf_eq]
          exact hinv.subtree_eq u hu huτ
      | right l p =>
        simp only [hctx, Option.some.injEq] at hstep; subst hstep
        have hpτ : p ∈ τ := hfctx (hctx ▸ Finset.mem_insert_self p _)
        have hctx' : ctxKeys ctx' ⊆ τ := fun k hk =>
          hfctx (hctx ▸ Finset.mem_insert_of_mem hk)
        have hins : Insert.insert f.key τ = τ := Finset.insert_eq_of_mem hfkey
        set t₁ : BinaryTree α := .node p l (.node f.key f.leftSub f.rightSub)
        set t₂ : BinaryTree α := .node f.key (.node p l f.leftSub) f.rightSub
        have hf_eq : f.toTree = plug t₁ ctx' := by simp [Focus.toTree, Focus.sub, hctx, t₁]
        have hf'_eq : (⟨f.key, .node p l f.leftSub, f.rightSub, ctx'⟩ : Focus α).toTree =
            plug t₂ ctx' := rfl
        have he_local : elements t₁ = elements t₂ := by
          simp only [t₁, t₂, elements, Finset.union_insert, Finset.insert_union, Finset.union_assoc,
            Finset.insert_comm p f.key]
        have he_tree : elements (plug t₂ ctx') = elements (plug t₁ ctx') :=
          elements_plug_congr ctx' he_local.symm
        have hord_local : Ordered t₁ → Ordered t₂ := fun h => by
          obtain ⟨hA, ⟨hB, hC, hBx, hxC⟩, hAp, hpx⟩ := h
          have hpx' : p < f.key := hpx f.key (mem_elements_node.mpr (.inl rfl))
          refine ⟨⟨hA, hB, hAp, fun y hy => hpx y (mem_elements_node.mpr (.inr (.inl hy)))⟩,
            hC, fun y hy => ?_, hxC⟩
          rcases mem_elements_node.mp hy with rfl | hy | hy
          exacts [hpx', lt_trans (hAp y hy) hpx', hBx y hy]
        have hord' : Ordered (plug t₂ ctx') :=
          ordered_plug_congr ctx' he_local hord_local (hf_eq ▸ hord)
        have hsub_untouched :
            ∀ u, u ∉ τ → subtreeAt u (plug t₂ ctx') = subtreeAt u (plug t₁ ctx') :=
          fun u huτ => by
            have huc' : u ∉ ctxKeys ctx' := fun h => huτ (hctx' h)
            by_cases hut₁ : u ∈ elements t₁
            · have hup : u ≠ p := fun h => huτ (h ▸ hpτ)
              have hux : u ≠ f.key := fun h => huτ (h ▸ hfkey)
              have h1 := subtreeAt_plug_of_mem (hf_eq ▸ hord) hut₁
              have h2 := subtreeAt_plug_of_mem hord' (he_local ▸ hut₁)
              rw [h1, h2]
              have hord₁ : Ordered t₁ := ordered_of_ordered_plug (hf_eq ▸ hord)
              have hord₂ : Ordered t₂ := ordered_of_ordered_plug hord'
              rcases mem_elements_node.mp hut₁ with rfl | huA | hux_mem
              · exact (hup rfl).elim
              · have hup_lt : u < p := hord₁.2.2.1 u huA
                have hux_lt : u < f.key := hord₂.2.2.1 u (mem_elements_node.mpr (.inr (.inl huA)))
                simp [t₁, t₂, subtreeAt_node_of_lt hup_lt, subtreeAt_node_of_lt hux_lt]
              · rcases mem_elements_node.mp hux_mem with rfl | huB | huC
                · exact (hux rfl).elim
                · have hux_lt : u < f.key := hord₁.2.1.2.2.1 u huB
                  have hpu_lt : p < u := hord₁.2.2.2 u hux_mem
                  simp [t₁, t₂, subtreeAt_node_of_gt hpu_lt, subtreeAt_node_of_lt hux_lt]
                · have hxu_lt : f.key < u := hord₁.2.1.2.2.2 u huC
                  have hpu_lt : p < u := hord₁.2.2.2 u hux_mem
                  simp [t₁, t₂, subtreeAt_node_of_gt hpu_lt, subtreeAt_node_of_gt hxu_lt]
            · exact (subtreeAt_plug_congr_of_notMem he_local (hf_eq ▸ hord) hord' hut₁ huc').symm
        have hupper_after : IsUpperSet (plug t₂ ctx') τ := by
          intro u v huv hv
          by_contra huτ
          have hsub_eq := hsub_untouched u huτ
          have huv₁ : Ancestor f.toTree u v := by
            rw [hf_eq, Ancestor, ← hsub_eq]; exact huv
          exact huτ (hinv.upper_after u v huv₁ hv)
        refine ⟨hf'_eq.symm ▸ hord', hins.symm ▸ ⟨?_, hinv.touched_subset, hinv.upper_before,
          hf'_eq.symm ▸ hupper_after, fun u hu huτ => ?_⟩, hins.symm ▸ hfkey, hins.symm ▸ hctx'⟩
        · rw [hf'_eq, he_tree, ← hf_eq, hinv.elements_eq]
        · rw [hf'_eq, hsub_untouched u huτ, ← hf_eq]
          exact hinv.subtree_eq u hu huτ

private theorem runSteps_preserves_ordered_and_untouched {t : BinaryTree α} (ht : Ordered t)
    {f f' : Focus α} {τ τ' : Finset α} {steps : List BSTStep}
    (hrun : runSteps f τ steps = some (f', τ'))
    (hord : Ordered f.toTree) (hinv : UntouchedPreserved t f.toTree τ)
    (hfkey : f.key ∈ τ) (hfctx : ctxKeys f.ctx ⊆ τ) :
    Ordered f'.toTree ∧ UntouchedPreserved t f'.toTree τ' := by
  induction steps generalizing f τ with
  | nil =>
    simp only [runSteps_nil, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨hord, hinv⟩
  | cons s ss ih =>
    simp only [runSteps] at hrun
    cases hstep : f.applyStep? s with
    | none => simp [hstep] at hrun
    | some f₁ =>
      simp only [hstep] at hrun
      obtain ⟨hord₁, hinv₁, hfkey₁, hfctx₁⟩ :=
        applyStep?_preserves_ordered_and_untouched ht hstep hord hinv hfkey hfctx
      exact ih hrun hord₁ hinv₁ hfkey₁ hfctx₁

/-- Every sequence of atomic `BSTStep`s starting from the root of an `Ordered` tree `t` preserves
`Ordered` and satisfies `UntouchedPreserved t f'.toTree τ`. -/
theorem runSteps_ofTree?_spec {t : BinaryTree α} (ht : Ordered t) {f₀ f' : Focus α}
    {τ : Finset α} {steps : List BSTStep}
    (hstart : Focus.ofTree? t = some f₀)
    (hrun : runSteps f₀ {f₀.key} steps = some (f', τ)) :
    Ordered f'.toTree ∧ UntouchedPreserved t f'.toTree τ := by
  cases t with
  | nil => simp [Focus.ofTree?] at hstart
  | node a l r =>
    simp only [Focus.ofTree?, Option.some.injEq] at hstart; subst hstart
    have hupper0 : IsUpperSet (.node a l r) {a} := by
      intro u v huv hv
      have hva : v = a := Finset.mem_singleton.mp hv
      rw [hva] at huv
      have hu_mem : u ∈ elements (.node a l r) := huv.mem_left ht
      have hanc_a : Ancestor (.node a l r) a u := by
        rw [Ancestor, subtreeAt_node_self]; exact hu_mem
      exact Finset.mem_singleton.mpr (Ancestor.antisymm ht huv hanc_a)
    have hinv0 : UntouchedPreserved (.node a l r) (.node a l r) {a} :=
      ⟨rfl, Finset.singleton_subset_iff.mpr (mem_elements_node.mpr (.inl rfl)),
       hupper0, hupper0, fun _ _ _ => rfl⟩
    exact runSteps_preserves_ordered_and_untouched ht hrun ht hinv0
      (Finset.mem_singleton_self a) (by simp)

/-- A valid single-access transition from `t` to `t'` serving key `x` in the atomic
pointer-and-rotation BST model: starting at the root, executing `steps` visits `x` (`x ∈ touched`)
and produces `t'`. -/
structure BSTAccess (t : BinaryTree α) (x : α) (t' : BinaryTree α) where
  /-- Initial focus at the root of `t`. -/
  rootFocus : Focus α
  /-- Atomic pointer moves and rotations executed during the access. -/
  steps : List BSTStep
  /-- Final pointer focus after executing `steps`. -/
  finalFocus : Focus α
  /-- Set of distinct keys visited by the pointer during `steps`. -/
  touched : Finset α
  /-- Execution starts at the root of `t`. -/
  hstart : Focus.ofTree? t = some rootFocus
  /-- Running `steps` from the root succeeds with final focus and touched key set. -/
  hrun : runSteps rootFocus {rootFocus.key} steps = some (finalFocus, touched)
  /-- The resulting tree is `t'`. -/
  hfinal : finalFocus.toTree = t'
  /-- The accessed key `x` is visited during the access. -/
  haccess : x ∈ touched

/-- Atomic step cost of a single access: `1` for initializing the pointer at the root plus one per
atomic move or rotation. -/
@[expose] def BSTAccess.stepCost {t t' : BinaryTree α} {x : α} (a : BSTAccess t x t') : ℕ :=
  a.steps.length + 1

/-- Touched-node cost of a single access: the number of distinct nodes visited by the pointer. -/
@[expose] def BSTAccess.touchedCost {t t' : BinaryTree α} {x : α} (a : BSTAccess t x t') : ℕ :=
  a.touched.card

theorem BSTAccess.touchedCost_le_stepCost {t t' : BinaryTree α} {x : α} (a : BSTAccess t x t') :
    a.touchedCost ≤ a.stepCost := by
  obtain ⟨_, hcard⟩ := runSteps_subset_and_card a.hrun
  simp only [BSTAccess.touchedCost, BSTAccess.stepCost, Finset.card_singleton] at hcard ⊢
  omega

theorem BSTAccess.one_le_touchedCost {t t' : BinaryTree α} {x : α} (a : BSTAccess t x t') :
    1 ≤ a.touchedCost :=
  Finset.card_pos.mpr ⟨x, a.haccess⟩

theorem BSTAccess.ordered_after {t t' : BinaryTree α} {x : α} (a : BSTAccess t x t')
    (ht : Ordered t) : Ordered t' :=
  a.hfinal ▸ (runSteps_ofTree?_spec ht a.hstart a.hrun).1

theorem BSTAccess.untouchedPreserved {t t' : BinaryTree α} {x : α} (a : BSTAccess t x t')
    (ht : Ordered t) : UntouchedPreserved t t' a.touched := by
  have h := (runSteps_ofTree?_spec ht a.hstart a.hrun).2
  rwa [a.hfinal] at h

/-- A valid pointer-and-rotation BST execution serving an access sequence `xs` from initial tree
`t`. -/
inductive BSTExecution : BinaryTree α → List α → Type _
  /-- Empty access sequence leaves `t` unchanged at zero cost. -/
  | nil (t : BinaryTree α) : BSTExecution t []
  /-- Serve `x` by an atomic access `t ↦ t'`, then serve the remaining sequence `xs` from `t'`. -/
  | cons {t t' : BinaryTree α} {x : α} {xs : List α}
      (head : BSTAccess t x t') (tail : BSTExecution t' xs) : BSTExecution t (x :: xs)

/-- Final tree after a `BSTExecution`. -/
@[expose] def BSTExecution.finalTree : {t : BinaryTree α} → {xs : List α} →
    BSTExecution t xs → BinaryTree α
  | t, [], .nil _ => t
  | _, _ :: _, .cons _ tail => tail.finalTree

/-- Total atomic step cost across a `BSTExecution`. -/
@[expose] def BSTExecution.stepCost : {t : BinaryTree α} → {xs : List α} →
    BSTExecution t xs → ℕ
  | _, [], .nil _ => 0
  | _, _ :: _, .cons head tail => head.stepCost + tail.stepCost

/-- Total touched-node cost across a `BSTExecution`. -/
@[expose] def BSTExecution.touchedCost : {t : BinaryTree α} → {xs : List α} →
    BSTExecution t xs → ℕ
  | _, [], .nil _ => 0
  | _, _ :: _, .cons head tail => head.touchedCost + tail.touchedCost

theorem BSTExecution.touchedCost_le_stepCost {t : BinaryTree α} {xs : List α}
    (e : BSTExecution t xs) : e.touchedCost ≤ e.stepCost := by
  induction e with
  | nil _ => exact le_rfl
  | cons head _ ih => exact Nat.add_le_add head.touchedCost_le_stepCost ih

theorem BSTExecution.length_le_touchedCost {t : BinaryTree α} {xs : List α}
    (e : BSTExecution t xs) : xs.length ≤ e.touchedCost := by
  induction e with
  | nil _ => exact le_rfl
  | cons head _ ih =>
    simp only [List.length_cons, BSTExecution.touchedCost]
    have := head.one_le_touchedCost
    omega

/-- Single step in the touched-subtree BST model: an upward-closed set `touched` containing `x`
is restructured arbitrarily while leaving all untouched subtrees identical. -/
structure TouchedStep (t : BinaryTree α) (x : α) (t' : BinaryTree α) where
  /-- Upward-closed touched top subtree. -/
  touched : Finset α
  /-- Resulting tree satisfies `Ordered`. -/
  ordered_after : Ordered t'
  /-- Untouched nodes preserve their subtrees and `touched` is upward-closed before and after. -/
  preserved : UntouchedPreserved t t' touched
  /-- The accessed key `x` lies in `touched`. -/
  accessed : x ∈ touched

/-- Sequence of touched-subtree steps serving `xs` from `t`. -/
inductive TouchedExecution : BinaryTree α → List α → Type _
  /-- Empty access sequence leaves `t` unchanged at zero cost. -/
  | nil (t : BinaryTree α) : TouchedExecution t []
  /-- One touched-subtree step followed by the remainder of the sequence. -/
  | cons {t t' : BinaryTree α} {x : α} {xs : List α}
      (head : TouchedStep t x t') (tail : TouchedExecution t' xs) : TouchedExecution t (x :: xs)

/-- Total touched-node cost of a `TouchedExecution`. -/
@[expose] def TouchedExecution.cost : {t : BinaryTree α} → {xs : List α} →
    TouchedExecution t xs → ℕ
  | _, [], .nil _ => 0
  | _, _ :: _, .cons head tail => head.touched.card + tail.cost

/-- The BST before step `i` (and the final tree at `i = xs.length`) along a `TouchedExecution`. -/
@[expose] def TouchedExecution.treeAt : {t : BinaryTree α} → {xs : List α} →
    TouchedExecution t xs → Fin (xs.length + 1) → BinaryTree α
  | t, [], .nil _, _ => t
  | t, _ :: _, .cons _ _, ⟨0, _⟩ => t
  | _, _ :: _, .cons _ tail, ⟨i + 1, hi⟩ => tail.treeAt ⟨i, Nat.lt_of_succ_lt_succ hi⟩

/-- The touched key set `τ_i` at step `i` of a `TouchedExecution`. -/
@[expose] def TouchedExecution.touchedAt : {t : BinaryTree α} → {xs : List α} →
    TouchedExecution t xs → Fin xs.length → Finset α
  | _, _ :: _, .cons head _, ⟨0, _⟩ => head.touched
  | _, _ :: _, .cons _ tail, ⟨i + 1, hi⟩ => tail.touchedAt ⟨i, Nat.lt_of_succ_lt_succ hi⟩

theorem TouchedExecution.ordered_treeAt {t : BinaryTree α} {xs : List α}
    (e : TouchedExecution t xs) (ht : Ordered t) (i : Fin (xs.length + 1)) :
    Ordered (e.treeAt i) := by
  induction e with
  | nil _ => exact ht
  | cons head tail ih =>
    rcases i with ⟨_ | i, hi⟩
    · exact ht
    · exact ih head.ordered_after ⟨i, Nat.lt_of_succ_lt_succ hi⟩

theorem TouchedExecution.elements_treeAt {t : BinaryTree α} {xs : List α}
    (e : TouchedExecution t xs) (i : Fin (xs.length + 1)) :
    elements (e.treeAt i) = elements t := by
  induction e with
  | nil _ => rfl
  | cons head tail ih =>
    rcases i with ⟨_ | i, hi⟩
    · rfl
    · exact (ih ⟨i, Nat.lt_of_succ_lt_succ hi⟩).trans head.preserved.elements_eq

theorem TouchedExecution.step_spec {t : BinaryTree α} {xs : List α}
    (e : TouchedExecution t xs) (i : Fin xs.length) :
    UntouchedPreserved (e.treeAt i.castSucc) (e.treeAt i.succ) (e.touchedAt i) ∧
      xs[i] ∈ e.touchedAt i := by
  induction e with
  | nil _ => exact Fin.elim0 i
  | cons head tail ih =>
    rcases i with ⟨_ | i, hi⟩
    · cases tail <;> exact ⟨head.preserved, head.accessed⟩
    · exact ih ⟨i, Nat.lt_of_succ_lt_succ hi⟩

theorem TouchedExecution.cost_eq_sum {t : BinaryTree α} {xs : List α}
    (e : TouchedExecution t xs) :
    e.cost = ∑ i : Fin xs.length, (e.touchedAt i).card := by
  induction e with
  | nil _ => simp [TouchedExecution.cost]
  | cons head tail ih =>
    simp only [TouchedExecution.cost, List.length_cons, Fin.sum_univ_succ, ih]
    rfl

/-- Every atomic `BSTAccess` induces a `TouchedStep` with the exact same touched node set. -/
@[expose] def BSTAccess.toTouchedStep {t t' : BinaryTree α} {x : α}
    (ht : Ordered t) (a : BSTAccess t x t') : TouchedStep t x t' where
  touched := a.touched
  ordered_after := a.ordered_after ht
  preserved := a.untouchedPreserved ht
  accessed := a.haccess

/-- Every atomic `BSTExecution` induces a `TouchedExecution` of cost `e.touchedCost`. -/
@[expose] def BSTExecution.toTouchedExecution : {t : BinaryTree α} → {xs : List α} →
    Ordered t → BSTExecution t xs → TouchedExecution t xs
  | t, [], _, .nil _ => .nil t
  | _, _ :: _, ht, .cons head tail =>
      .cons (head.toTouchedStep ht) (tail.toTouchedExecution (head.ordered_after ht))

@[simp] theorem BSTExecution.cost_toTouchedExecution {t : BinaryTree α} {xs : List α}
    (ht : Ordered t) (e : BSTExecution t xs) :
    (e.toTouchedExecution ht).cost = e.touchedCost := by
  induction e with
  | nil _ => rfl
  | cons head tail ih =>
    simp only [BSTExecution.toTouchedExecution, TouchedExecution.cost, BSTExecution.touchedCost,
      BSTAccess.toTouchedStep, BSTAccess.touchedCost, ih (head.ordered_after ht)]

end BSTModel

/-! ### Online BST Strategies, Splay-Tree Compilation, and Dynamic Optimality -/

section OnlineAndSplay

variable {α : Type*} [LinearOrder α]

/-- An online BST strategy maintaining internal memory `Mem` and serving each request `x`
with an atomic `BSTAccess` depending only on the current tree, internal memory, and `x`. -/
structure OnlineBSTStrategy (α : Type*) [LinearOrder α] where
  /-- Auxiliary internal state maintained by the strategy. -/
  Mem : Type
  /-- Initial internal state given the initial BST. -/
  init : BinaryTree α → Mem
  /-- Invariant tying the concrete BST to internal memory. -/
  Inv : BinaryTree α → Mem → Prop
  /-- The invariant holds on every ordered initial tree. -/
  init_inv : ∀ t, Ordered t → Inv t (init t)
  /-- Serve a single successful access `x ∈ elements t` online. -/
  serve : ∀ {t : BinaryTree α} (m : Mem) (x : α),
    Ordered t → Inv t m → x ∈ elements t →
    Σ t' : BinaryTree α, BSTAccess t x t' × { m' : Mem // Inv t' m' }

/-- Run an `OnlineBSTStrategy` from a given internal state on an access sequence `xs`. -/
@[expose] def OnlineBSTStrategy.executeFrom (S : OnlineBSTStrategy α) :
    {t : BinaryTree α} → (m : S.Mem) → Ordered t → S.Inv t m →
    (xs : List α) → (∀ x ∈ xs, x ∈ elements t) → BSTExecution t xs
  | t, _, _, _, [], _ => .nil t
  | _, m, ht, hinv, x :: xs, hxs =>
      let ⟨_, acc, ⟨m', hinv'⟩⟩ := S.serve m x ht hinv (hxs x List.mem_cons_self)
      have ht' := acc.ordered_after ht
      have hxs' : ∀ y ∈ xs, y ∈ elements _ := fun y hy =>
        (acc.untouchedPreserved ht).elements_eq.symm ▸ hxs y (List.mem_cons_of_mem x hy)
      .cons acc (S.executeFrom m' ht' hinv' xs hxs')

/-- Execute an `OnlineBSTStrategy` from an ordered initial tree `t₀`. -/
@[expose] def OnlineBSTStrategy.execute (S : OnlineBSTStrategy α) {t₀ : BinaryTree α}
    (ht₀ : Ordered t₀) {xs : List α} (hxs : ∀ x ∈ xs, x ∈ elements t₀) :
    BSTExecution t₀ xs :=
  S.executeFrom (S.init t₀) ht₀ (S.init_inv t₀ ht₀) xs hxs

/-- Downward pointer moves following the search path of `focusSearch x t []`. -/
@[expose] def searchSteps (x : α) : BinaryTree α → List BSTStep
  | .nil => []
  | .node a l r =>
      if x < a then
        match l with
        | .nil => []
        | .node _ _ _ => .moveLeft :: searchSteps x l
      else if a < x then
        match r with
        | .nil => []
        | .node _ _ _ => .moveRight :: searchSteps x r
      else []

/-- Upward pointer moves and rotations implementing bottom-up `splayUp` (`zig`, `zig-zig`, and
`zig-zag`) in the atomic `BSTStep` machine. -/
@[expose] def splayUpSteps : List (Frame α) → List BSTStep
  | [] => []
  | [_] => [.rotateUp]
  | .left _ _ :: .left _ _ :: ctx =>
      .moveUp :: .rotateUp :: .moveLeft :: .rotateUp :: splayUpSteps ctx
  | .right _ _ :: .right _ _ :: ctx =>
      .moveUp :: .rotateUp :: .moveRight :: .rotateUp :: splayUpSteps ctx
  | .right _ _ :: .left _ _ :: ctx =>
      .rotateUp :: .rotateUp :: splayUpSteps ctx
  | .left _ _ :: .right _ _ :: ctx =>
      .rotateUp :: .rotateUp :: splayUpSteps ctx

/-- Final root focus reached by `splayUpSteps`. -/
private def splayUpFocus (x : α) (l r : BinaryTree α) : List (Frame α) → Focus α
  | [] => ⟨x, l, r, []⟩
  | [.left p c] => ⟨x, l, .node p r c, []⟩
  | [.right c p] => ⟨x, .node p c l, r, []⟩
  | .left p c :: .left g d :: ctx => splayUpFocus x l (.node p r (.node g c d)) ctx
  | .right c p :: .right d g :: ctx => splayUpFocus x (.node p (.node g d c) l) r ctx
  | .right a p :: .left g d :: ctx => splayUpFocus x (.node p a l) (.node g r d) ctx
  | .left p c :: .right d g :: ctx => splayUpFocus x (.node g d l) (.node p r c) ctx

/-- Full atomic `BSTStep` sequence implementing `SplayTree.splay x t`. -/
@[expose] def splaySteps (x : α) (t : BinaryTree α) : List BSTStep :=
  match focusSearch x t [] with
  | none => []
  | some f => searchSteps x t ++ splayUpSteps f.ctx

omit [LinearOrder α] in
private theorem length_splayUpSteps_le (ctx : List (Frame α)) :
    (splayUpSteps ctx).length ≤ 2 * ctx.length := by
  induction ctx using splayUpSteps.induct with
  | case1 => simp [splayUpSteps]
  | case2 => simp [splayUpSteps]
  | case3 _ _ _ _ ctx ih | case4 _ _ _ _ ctx ih | case5 _ _ _ _ ctx ih | case6 _ _ _ _ ctx ih =>
    simp only [splayUpSteps, List.length_cons] at ih ⊢; omega

private theorem disjoint_elements_ctxKeys {t : BinaryTree α} {ctx : List (Frame α)}
    (ho : Ordered (plug t ctx)) : Disjoint (elements t) (ctxKeys ctx) := by
  induction ctx generalizing t with
  | nil => simp
  | cons f ctx ih =>
    cases f with
    | left p r =>
      have hord : Ordered (.node p t r) := ordered_of_ordered_plug ho
      have hdisj := ih (t := .node p t r) ho
      rw [ctxKeys_left, Finset.disjoint_insert_right]
      refine ⟨fun hp => lt_irrefl p (hord.2.2.1 p hp),
        Finset.disjoint_of_subset_left (fun y hy => mem_elements_node.mpr (.inr (.inl hy))) hdisj⟩
    | right l p =>
      have hord : Ordered (.node p l t) := ordered_of_ordered_plug ho
      have hdisj := ih (t := .node p l t) ho
      rw [ctxKeys_right, Finset.disjoint_insert_right]
      refine ⟨fun hp => lt_irrefl p (hord.2.2.2 p hp),
        Finset.disjoint_of_subset_left (fun y hy => mem_elements_node.mpr (.inr (.inr hy))) hdisj⟩

private theorem card_ctxKeys_eq_length {t : BinaryTree α} {ctx : List (Frame α)}
    (ho : Ordered (plug t ctx)) : (ctxKeys ctx).card = ctx.length := by
  induction ctx generalizing t with
  | nil => rfl
  | cons f ctx ih =>
    cases f with
    | left p r =>
      have hnot : p ∉ ctxKeys ctx :=
        Finset.disjoint_left.mp (disjoint_elements_ctxKeys (t := .node p t r) ho)
          (mem_elements_node.mpr (.inl rfl))
      simp [ctxKeys_left, Finset.card_insert_of_notMem hnot, ih (t := .node p t r) ho]
    | right l p =>
      have hnot : p ∉ ctxKeys ctx :=
        Finset.disjoint_left.mp (disjoint_elements_ctxKeys (t := .node p l t) ho)
          (mem_elements_node.mpr (.inl rfl))
      simp [ctxKeys_right, Finset.card_insert_of_notMem hnot, ih (t := .node p l t) ho]

private theorem runSteps_searchSteps_aux {x : α} {t : BinaryTree α} {ctx : List (Frame α)}
    {f : Focus α} {a : α} {l r : BinaryTree α}
    (ht : t = .node a l r) (hf : focusSearch x t ctx = some f) :
    runSteps ⟨a, l, r, ctx⟩ (Insert.insert a (ctxKeys ctx)) (searchSteps x t) =
      some (f, Insert.insert f.key (ctxKeys f.ctx)) ∧
    (searchSteps x t).length + ctx.length = f.ctx.length := by
  induction t generalizing ctx a l r with
  | nil => simp at ht
  | node k L R ihl ihr =>
    obtain ⟨rfl, rfl, rfl⟩ := BinaryTree.node.inj ht
    simp only [searchSteps, focusSearch] at hf ⊢
    split_ifs at hf ⊢ with hxk hkx
    · cases hL : L with
      | nil =>
        simp only [hL, focusSearch, Option.none_or, Option.some.injEq] at hf
        subst hf
        simp
      | node a' l' r' =>
        have hne : focusSearch x (.node a' l' r') (.left k R :: ctx) ≠ none := by
          simp [focusSearch_eq_none_iff]
        cases hf' : focusSearch x (.node a' l' r') (.left k R :: ctx) with
        | none => exact (hne hf').elim
        | some f' =>
          simp only [hL, hf', Option.some_or, Option.some.injEq] at hf
          subst hf
          obtain ⟨hrun, hlen⟩ := ihl (ctx := .left k R :: ctx) hL (hL.symm ▸ hf')
          refine ⟨?_, ?_⟩
          · simpa only [runSteps, Focus.applyStep?, hL, ctxKeys_left] using hrun
          · simp only [List.length_cons, hL] at hlen ⊢; omega
    · cases hR : R with
      | nil =>
        simp only [hR, focusSearch, Option.none_or, Option.some.injEq] at hf
        subst hf
        simp
      | node a' l' r' =>
        have hne : focusSearch x (.node a' l' r') (.right L k :: ctx) ≠ none := by
          simp [focusSearch_eq_none_iff]
        cases hf' : focusSearch x (.node a' l' r') (.right L k :: ctx) with
        | none => exact (hne hf').elim
        | some f' =>
          simp only [hR, hf', Option.some_or, Option.some.injEq] at hf
          subst hf
          obtain ⟨hrun, hlen⟩ := ihr (ctx := .right L k :: ctx) hR (hR.symm ▸ hf')
          refine ⟨?_, ?_⟩
          · simpa only [runSteps, Focus.applyStep?, hR, ctxKeys_right] using hrun
          · simp only [List.length_cons, hR] at hlen ⊢; omega
    · simp only [Option.some.injEq] at hf
      subst hf
      simp

private theorem runSteps_splayUpSteps (x : α) (l r : BinaryTree α) (ctx : List (Frame α))
    {τ : Finset α} (hx : x ∈ τ) (hctx : ctxKeys ctx ⊆ τ) :
    runSteps ⟨x, l, r, ctx⟩ τ (splayUpSteps ctx) = some (splayUpFocus x l r ctx, τ) ∧
      (splayUpFocus x l r ctx).toTree = (splayUp x l r ctx).tree := by
  induction l, r, ctx using splayUp.induct x with
  | case1 l r => exact ⟨rfl, rfl⟩
  | case2 l r p c =>
    refine ⟨?_, rfl⟩
    simp [splayUpSteps, splayUpFocus, runSteps, Focus.applyStep?, Finset.insert_eq_of_mem hx]
  | case3 l r c p =>
    refine ⟨?_, rfl⟩
    simp [splayUpSteps, splayUpFocus, runSteps, Focus.applyStep?, Finset.insert_eq_of_mem hx]
  | case4 l r p c g d ctx ih =>
    have hp : p ∈ τ := hctx (by simp)
    have hctx' : ctxKeys ctx ⊆ τ := fun k hk => hctx (by simp [hk])
    obtain ⟨hrun, htree⟩ := ih hctx'
    refine ⟨?_, htree⟩
    simp only [splayUpSteps, splayUpFocus, runSteps, Focus.applyStep?, Focus.sub,
      Finset.insert_eq_of_mem hp, Finset.insert_eq_of_mem hx]
    exact hrun
  | case5 l r c p d g ctx ih =>
    have hp : p ∈ τ := hctx (by simp)
    have hctx' : ctxKeys ctx ⊆ τ := fun k hk => hctx (by simp [hk])
    obtain ⟨hrun, htree⟩ := ih hctx'
    refine ⟨?_, htree⟩
    simp only [splayUpSteps, splayUpFocus, runSteps, Focus.applyStep?, Focus.sub,
      Finset.insert_eq_of_mem hp, Finset.insert_eq_of_mem hx]
    exact hrun
  | case6 l r a p g d ctx ih =>
    have hctx' : ctxKeys ctx ⊆ τ := fun k hk => hctx (by simp [hk])
    obtain ⟨hrun, htree⟩ := ih hctx'
    refine ⟨?_, htree⟩
    simp only [splayUpSteps, splayUpFocus, runSteps, Focus.applyStep?, Finset.insert_eq_of_mem hx]
    exact hrun
  | case7 l r p c d g ctx ih =>
    have hctx' : ctxKeys ctx ⊆ τ := fun k hk => hctx (by simp [hk])
    obtain ⟨hrun, htree⟩ := ih hctx'
    refine ⟨?_, htree⟩
    simp only [splayUpSteps, splayUpFocus, runSteps, Focus.applyStep?, Finset.insert_eq_of_mem hx]
    exact hrun

/-- Compile a single bottom-up `SplayTree.splay x t` on a present key `x ∈ elements t` into an
explicit atomic `BSTAccess t x (splay x t).tree`. -/
def splayAccess {t : BinaryTree α} (ht : Ordered t) {x : α}
    (hx : x ∈ elements t) : BSTAccess t x (splay x t).tree :=
  match t, ht, hx with
  | .nil, _, hx => absurd hx (by simp [elements])
  | .node a l r, ht, hx =>
      match hf : focusSearch x (.node a l r) [] with
      | none =>
          absurd ((focusSearch_eq_none_iff x (.node a l r) []).mp hf) (by simp)
      | some f =>
          { rootFocus := ⟨a, l, r, []⟩
            steps := searchSteps x (.node a l r) ++ splayUpSteps f.ctx
            finalFocus := splayUpFocus f.key f.leftSub f.rightSub f.ctx
            touched := Insert.insert f.key (ctxKeys f.ctx)
            hstart := rfl
            hrun := by
              have hdown := runSteps_searchSteps_aux (t := .node a l r) (ctx := []) rfl hf
              have hup := runSteps_splayUpSteps f.key f.leftSub f.rightSub f.ctx
                (τ := Insert.insert f.key (ctxKeys f.ctx)) (Finset.mem_insert_self _ _)
                (Finset.subset_insert _ _)
              have h1 : runSteps ⟨a, l, r, []⟩ {a} (searchSteps x (.node a l r)) =
                  some (f, Insert.insert f.key (ctxKeys f.ctx)) := by
                simpa only [ctxKeys_nil, Finset.insert_empty] using hdown.1
              exact runSteps_append h1 hup.1
            hfinal := by
              have hup := runSteps_splayUpSteps f.key f.leftSub f.rightSub f.ctx
                (τ := Insert.insert f.key (ctxKeys f.ctx)) (Finset.mem_insert_self _ _)
                (Finset.subset_insert _ _)
              simpa only [splay, hf] using hup.2
            haccess := by
              have hfx : f.key = x := (focusSearch_ordered_spec ht hf).2.1 hx
              exact hfx ▸ Finset.mem_insert_self _ _ }

/-- `splayAccess` executes the exact atomic step sequence produced by `splaySteps`. -/
theorem splayAccess_steps {t : BinaryTree α} (ht : Ordered t) {x : α}
    (hx : x ∈ elements t) :
    (splayAccess ht hx).steps = splaySteps x t := by
  cases t with
  | nil => simp [elements] at hx
  | node a l r =>
    simp only [splayAccess, splaySteps]
    split
    · rename_i hf
      exact (absurd ((focusSearch_eq_none_iff x (.node a l r) []).mp hf) (by simp))
    · rename_i f hf
      simp only [hf]

theorem splayAccess_touchedCost {t : BinaryTree α} (ht : Ordered t) {x : α}
    (hx : x ∈ elements t) :
    (splayAccess ht hx).touchedCost = (splay x t).rotations + 1 := by
  cases t with
  | nil => simp [elements] at hx
  | node a l r =>
    simp only [splayAccess, splay]
    split
    · rename_i hf
      exact (absurd ((focusSearch_eq_none_iff x (.node a l r) []).mp hf) (by simp))
    · rename_i f hf
      have hto : plug f.sub f.ctx = .node a l r := by
        simpa only [Focus.toTree, plug_nil] using (focusSearch_toTree_and_length hf).1
      have ho : Ordered (plug f.sub f.ctx) := hto.symm ▸ ht
      have hnot : f.key ∉ ctxKeys f.ctx :=
        Finset.disjoint_left.mp (disjoint_elements_ctxKeys ho) (mem_elements_node.mpr (.inl rfl))
      simp only [BSTAccess.touchedCost, hf, rotations_splayUp,
        Finset.card_insert_of_notMem hnot, card_ctxKeys_eq_length ho]

theorem splayAccess_stepCost_bounds {t : BinaryTree α} (ht : Ordered t) {x : α}
    (hx : x ∈ elements t) :
    (splay x t).rotations + 1 ≤ (splayAccess ht hx).stepCost ∧
      (splayAccess ht hx).stepCost ≤ 3 * (splay x t).rotations + 1 := by
  cases t with
  | nil => simp [elements] at hx
  | node a l r =>
    simp only [splayAccess, splay]
    split
    · rename_i hf
      exact (absurd ((focusSearch_eq_none_iff x (.node a l r) []).mp hf) (by simp))
    · rename_i f hf
      have hdown := (runSteps_searchSteps_aux (t := .node a l r) (ctx := []) rfl hf).2
      have hup := length_splayUpSteps_le f.ctx
      simp only [BSTAccess.stepCost, List.length_append, hf, rotations_splayUp]
      simp only [List.length_nil, add_zero] at hdown
      omega

/-- Stateless computable online BST strategy implementing Sleator and Tarjan's bottom-up splay
trees ([SleatorTarjan1985b]). -/
@[expose] def splayStrategy : OnlineBSTStrategy α where
  Mem := Unit
  init _ := ()
  Inv _ _ := True
  init_inv _ _ := trivial
  serve _ x ht _ hx := ⟨(splay x _).tree, splayAccess ht hx, ⟨(), trivial⟩⟩

private theorem splayStrategy_execute_cons {t₀ : BinaryTree α} (ht₀ : Ordered t₀)
    {x : α} {xs : List α} (hxs : ∀ y ∈ x :: xs, y ∈ elements t₀) :
    splayStrategy.execute ht₀ hxs =
      .cons (splayAccess ht₀ (hxs x List.mem_cons_self))
        (splayStrategy.execute (ordered_splay ht₀ x)
          (fun y hy => (elements_splay x t₀).symm ▸ hxs y (List.mem_cons_of_mem x hy))) :=
  rfl

/-- Executing `splayStrategy` on `xs` produces the exact final tree of `SplayTree.splaySeq`. -/
theorem splayStrategy_finalTree {t₀ : BinaryTree α} (ht₀ : Ordered t₀) {xs : List α}
    (hxs : ∀ x ∈ xs, x ∈ elements t₀) :
    (splayStrategy.execute ht₀ hxs).finalTree = (splaySeq xs t₀).1 := by
  induction xs generalizing t₀ with
  | nil => rfl
  | cons x xs ih =>
    rw [splayStrategy_execute_cons, BSTExecution.finalTree, splaySeq]
    exact ih (ordered_splay ht₀ x) _

/-- `splayStrategy`'s touched-node cost is lower-bounded by Sleator–Tarjan's rotation-plus-one
access cost `splaySeqCost`. -/
theorem splaySeqCost_le_splayStrategy_touchedCost {t₀ : BinaryTree α} (ht₀ : Ordered t₀)
    {xs : List α} (hxs : ∀ x ∈ xs, x ∈ elements t₀) :
    splaySeqCost xs t₀ ≤ (splayStrategy.execute ht₀ hxs).touchedCost := by
  induction xs generalizing t₀ with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [splayStrategy_execute_cons, BSTExecution.touchedCost, splaySeqCost_cons]
    have hhead := splayAccess_touchedCost ht₀ (hxs x List.mem_cons_self)
    have hst : splayCost (splay x t₀) ≤ (splay x t₀).rotations + 1 := by
      simp only [splayCost]; omega
    have htail := ih (ordered_splay ht₀ x)
      (fun y hy => (elements_splay x t₀).symm ▸ hxs y (List.mem_cons_of_mem x hy))
    omega

/-- `splayStrategy`'s touched-node cost is at most `2 * splaySeqCost`. -/
theorem splayStrategy_touchedCost_le {t₀ : BinaryTree α} (ht₀ : Ordered t₀)
    {xs : List α} (hxs : ∀ x ∈ xs, x ∈ elements t₀) :
    (splayStrategy.execute ht₀ hxs).touchedCost ≤ 2 * splaySeqCost xs t₀ := by
  induction xs generalizing t₀ with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [splayStrategy_execute_cons, BSTExecution.touchedCost, splaySeqCost_cons]
    have hhead := splayAccess_touchedCost ht₀ (hxs x List.mem_cons_self)
    have hst : (splay x t₀).rotations + 1 ≤ 2 * splayCost (splay x t₀) := by
      simp only [splayCost]; omega
    have htail := ih (ordered_splay ht₀ x)
      (fun y hy => (elements_splay x t₀).symm ▸ hxs y (List.mem_cons_of_mem x hy))
    omega

/-- `splayStrategy`'s atomic step cost is lower-bounded by `splaySeqCost`. -/
theorem splaySeqCost_le_splayStrategy_stepCost {t₀ : BinaryTree α} (ht₀ : Ordered t₀)
    {xs : List α} (hxs : ∀ x ∈ xs, x ∈ elements t₀) :
    splaySeqCost xs t₀ ≤ (splayStrategy.execute ht₀ hxs).stepCost :=
  (splaySeqCost_le_splayStrategy_touchedCost ht₀ hxs).trans
    (splayStrategy.execute ht₀ hxs).touchedCost_le_stepCost

/-- `splayStrategy`'s atomic step cost is at most `4 * splaySeqCost`. -/
theorem splayStrategy_stepCost_le {t₀ : BinaryTree α} (ht₀ : Ordered t₀)
    {xs : List α} (hxs : ∀ x ∈ xs, x ∈ elements t₀) :
    (splayStrategy.execute ht₀ hxs).stepCost ≤ 4 * splaySeqCost xs t₀ := by
  induction xs generalizing t₀ with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [splayStrategy_execute_cons, BSTExecution.stepCost, splaySeqCost_cons]
    have hhead := (splayAccess_stepCost_bounds ht₀ (hxs x List.mem_cons_self)).2
    have hst : 3 * (splay x t₀).rotations + 1 ≤ 4 * splayCost (splay x t₀) := by
      simp only [splayCost]; omega
    have htail := ih (ordered_splay ht₀ x)
      (fun y hy => (elements_splay x t₀).symm ▸ hxs y (List.mem_cons_of_mem x hy))
    omega

end OnlineAndSplay

/-! ### Dynamic Optimality Conjecture -/

section DynamicOptimality

/-- An online BST strategy family is **dynamically optimal** if there exists a universal constant
`c` such that on every linearly ordered key type `α`, every ordered initial BST `t₀`, every
successful access sequence `xs` of keys in `t₀`, and every valid (possibly offline)
pointer-and-rotation execution `e` serving `xs` from any ordered initial tree `t₀'` storing the
same key set, the strategy's step cost is at most `c * (e.stepCost + (elements t₀).card)`. -/
@[expose] def IsDynamicallyOptimal
    (strat : ∀ (α : Type) [LinearOrder α], OnlineBSTStrategy α) : Prop :=
  ∃ c : ℕ, ∀ (α : Type) [LinearOrder α] (t₀ t₀' : BinaryTree α)
    (ht₀ : Ordered t₀) (_ht₀' : Ordered t₀') (_helem : elements t₀' = elements t₀)
    (xs : List α) (hxs : ∀ x ∈ xs, x ∈ elements t₀)
    (e : BSTExecution t₀' xs),
    ((strat α).execute ht₀ hxs).stepCost ≤ c * (e.stepCost + (elements t₀).card)

/-- **Dynamic Optimality Conjecture** for splay trees ([SleatorTarjan1985b]):
bottom-up splay trees (`splayStrategy`) are dynamically optimal among all pointer-and-rotation
BST executions. By `splaySeqCost_le_splayStrategy_stepCost` and `splayStrategy_stepCost_le`,
this is equivalent up to a factor of `4` to comparing Sleator–Tarjan's rotation-plus-one access
cost `splaySeqCost xs t₀` against `e.stepCost + (elements t₀).card`. -/
@[expose] def DynamicOptimalityConjecture : Prop :=
  IsDynamicallyOptimal (fun _ _ => splayStrategy)

end DynamicOptimality

end Cslib.DataStructure.SplayTree
