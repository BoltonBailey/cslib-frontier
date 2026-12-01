/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.BSTModel

/-!
# Wilber's First Lower Bound (Interleave Bound) and Bit-Reversal Separation

This module formalizes Wilber's first lower bound (the **Interleave Bound**, [Wilber1989]) on the
cost of any binary search tree execution serving an access sequence `xs`, together with an explicit
bit-reversal sequence family witnessing an `Ω(m log n)` lower bound across all BST algorithms.

## Proof overview

Fix any static `Ordered` reference BST `P` storing the same key set as the dynamic BSTs. For each
key `y ∈ elements P`, partition `subtreeAt y P` into its strict left subtree `leftRegion P y` and
`rightRegion P y = {y} ∪ rightSubtree(y)`. Both regions and their union are order-convex in
`elements P`. Restricting `xs` to keys in `subtreeAt y P` and labeling left-region accesses by
`false` and right-region accesses by `true`, `interleave P y xs` counts adjacent left/right
alternations, and `wilberFirst P xs = ∑ y ∈ elements P, interleave P y xs`.

For every node `y` with nonempty `leftRegion P y` and every dynamic BST `T` on `elements P`, let
`v = topNode (elements (subtreeAt y P)) T` be the highest node of `y`'s reference subtree in `T`.
The **transition point** `transitionPoint? P y T` is the highest node in `T` of the opposite
region from `v` (`topNode (rightRegion P y) T` if `v ∈ leftRegion P y`, and
`topNode (leftRegion P y) T` otherwise). Three structural lemmas drive the lower bound:

1. **Injectivity (`transitionPoint?_inj`):** Distinct nodes `y₁ ≠ y₂` of `P` have distinct
   transition points in `T`.
2. **Stability (`transitionPoint?_stable`):** As long as `transitionPoint? P y T` is untouched
   during a `TouchedStep`, both the transition point and its side remain unchanged.
3. **Forced touch (`mem_touched_of_mem_side`):** Any access landing on the transition point's side
   must touch the transition point itself.

A 1-bit credit induction along any `TouchedExecution` yields `interleave P y xs ≤ 2 * touchCount y`
without any additive loss; summing over `y ∈ elements P` and applying injectivity at each time
step gives `wilberFirst P xs ≤ 2 * e.cost`, hence `wilberFirst P xs ≤ 2 * e.touchedCost` and
`wilberFirst P xs ≤ 2 * e.stepCost` for every atomic `BSTExecution`.

## Bit-reversal witness

Instantiating `P = completeBST 0 (d + 1)` (with `2^(d + 1) - 1` keys `{1, …, 2^(d + 1) - 1}`) and
the `r`-fold repeated bit-reversal permutation `bitRevLeaves 0 d` of its `2^d` odd leaves yields
the exact interleave sum `wilberFirst = d * r * 2^d - (2^d - 1)`, forcing
`d * m - (2^d - 1) ≤ 2 * e.stepCost` (`Ω(m log n)`) for every BST execution on `m = r * 2^d`
accesses.

## Main definitions

* `alternations`: number of adjacent flips in a `List Bool`.
* `leftRegion`, `rightRegion`, `regionSides`, `interleave`, `wilberFirst`: reference-tree left and
  right regions, projected side sequences, per-node interleaves, and Wilber's first lower bound.
* `transitionPoint?`: Wilber's transition point and its side in a dynamic BST.
* `completeBST`, `zipInterleave`, `bitRev`, `bitRevLeaves`: balanced reference tree and
  bit-reversal access sequences.

## Main results

* `wilberFirst_le_two_mul_cost`, `wilberFirst_le_two_mul_touchedCost`,
  `wilberFirst_le_two_mul_stepCost`: **Wilber's First Lower Bound (Interleave Bound)**
  ([Wilber1989]) for all touched-subtree and pointer-and-rotation BST executions.
* `bitRevLeaves_eq_map_bitRev`: agreement of `bitRevLeaves` with the explicit `bitRev` permutation.
* `wilberFirst_completeBST_replicate_bitRevLeaves`, `bitRev_stepCost_lower_bound`: exact
  `d * r * 2^d - (2^d - 1)` interleave evaluation and `Ω(m log n)` BST cost lower bound.

## References

* [Wilber1989] Robert Wilber, *Lower Bounds for Accessing Binary Search Trees with Rotations*,
  SIAM Journal on Computing 18(1), 56–67, 1989 (cited at topic level; journal full text not
  inspected).
-/

public section

namespace Cslib.DataStructure.SplayTree

open Cslib.DataStructure.SearchTree (elements Ordered mem_elements_node)

/-! ### Boolean Alternation Counts -/

section Alternations

/-- Number of adjacent flips (`a ≠ b`) in a list of booleans. -/
@[expose] def alternations : List Bool → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (if a ≠ b then 1 else 0) + alternations (b :: rest)

/-- Stateful version of `alternations` tracking the previous boolean seen (if any). -/
private def alternationsFrom : Option Bool → List Bool → ℕ
  | _, [] => 0
  | none, b :: rest => alternationsFrom (some b) rest
  | some a, b :: rest => (if a ≠ b then 1 else 0) + alternationsFrom (some b) rest

@[simp] theorem alternations_nil : alternations [] = 0 := rfl

@[simp] theorem alternations_singleton (b : Bool) : alternations [b] = 0 := rfl

@[simp] theorem alternations_cons_cons (a b : Bool) (rest : List Bool) :
    alternations (a :: b :: rest) = (if a ≠ b then 1 else 0) + alternations (b :: rest) := rfl

private theorem alternationsFrom_some_eq (a : Bool) (rest : List Bool) :
    alternationsFrom (some a) rest = alternations (a :: rest) := by
  induction rest generalizing a with
  | nil => rfl
  | cons b rest ih => simp only [alternationsFrom, alternations_cons_cons, ih]

private theorem alternationsFrom_none_eq (bs : List Bool) :
    alternationsFrom none bs = alternations bs := by
  cases bs with
  | nil => rfl
  | cons b rest => exact alternationsFrom_some_eq b rest

private theorem alternations_eq_zero_of_all_eq {bs : List Bool} {c : Bool}
    (h : ∀ b ∈ bs, b = c) : alternations bs = 0 := by
  induction bs with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tail =>
      have ha : a = c := h a List.mem_cons_self
      have hb : b = c := h b (List.mem_cons_of_mem a List.mem_cons_self)
      have hab : a = b := ha.trans hb.symm
      simp only [alternations_cons_cons, hab, ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
      exact ih fun z hz => h z (List.mem_cons_of_mem a hz)

end Alternations

/-! ### Reference-Tree Regions and Interleave Bound -/

section WilberFirst

variable {α : Type*} [LinearOrder α]

/-- Strict left-subtree region `L(y)` of key `y` in reference tree `P`. -/
@[expose] def leftRegion (P : BinaryTree α) (y : α) : Finset α :=
  match subtreeAt y P with
  | .nil => ∅
  | .node _ l _ => elements l

/-- Right region `R(y) = {y} ∪ rightSubtree(y)` of key `y` in reference tree `P`. -/
@[expose] def rightRegion (P : BinaryTree α) (y : α) : Finset α :=
  match subtreeAt y P with
  | .nil => ∅
  | .node a _ r => Insert.insert a (elements r)

private theorem leftRegion_union_rightRegion {P : BinaryTree α} (hP : Ordered P) (y : α) :
    leftRegion P y ∪ rightRegion P y = elements (subtreeAt y P) := by
  by_cases hy : y ∈ elements P
  · obtain ⟨l, r, hnode⟩ := exists_subtreeAt_node hP hy
    ext z
    simp only [leftRegion, rightRegion, hnode, Finset.mem_union, Finset.mem_insert,
      mem_elements_node]
    tauto
  · have hnil := (subtreeAt_eq_nil_iff hP y).mpr hy
    simp [leftRegion, rightRegion, hnil, elements]

private theorem leftRegion_lt {P : BinaryTree α} (hP : Ordered P) {y z : α}
    (hz : z ∈ leftRegion P y) : z < y := by
  by_cases hy : y ∈ elements P
  · obtain ⟨l, r, hnode⟩ := exists_subtreeAt_node hP hy
    have hord : Ordered (.node y l r) := hnode ▸ ordered_subtreeAt hP y
    simp only [leftRegion, hnode] at hz
    exact hord.2.2.1 z hz
  · simp [leftRegion, (subtreeAt_eq_nil_iff hP y).mpr hy] at hz

private theorem rightRegion_ge {P : BinaryTree α} (hP : Ordered P) {y z : α}
    (hz : z ∈ rightRegion P y) : y ≤ z := by
  by_cases hy : y ∈ elements P
  · obtain ⟨l, r, hnode⟩ := exists_subtreeAt_node hP hy
    have hord : Ordered (.node y l r) := hnode ▸ ordered_subtreeAt hP y
    simp only [rightRegion, hnode, Finset.mem_insert] at hz
    rcases hz with rfl | hz
    · exact le_rfl
    · exact (hord.2.2.2 z hz).le
  · simp [rightRegion, (subtreeAt_eq_nil_iff hP y).mpr hy] at hz

private theorem disjoint_leftRegion_rightRegion {P : BinaryTree α} (hP : Ordered P) (y : α) :
    Disjoint (leftRegion P y) (rightRegion P y) :=
  Finset.disjoint_left.mpr fun _ hzl hzr =>
    not_le_of_gt (leftRegion_lt hP hzl) (rightRegion_ge hP hzr)

private theorem mem_rightRegion_self {P : BinaryTree α} (hP : Ordered P) {y : α}
    (hy : y ∈ elements P) : y ∈ rightRegion P y := by
  obtain ⟨l, r, hnode⟩ := exists_subtreeAt_node hP hy
  simp [rightRegion, hnode]

private theorem leftRegion_subset_elements {P : BinaryTree α} (hP : Ordered P) (y : α) :
    leftRegion P y ⊆ elements P :=
  (Finset.subset_union_left.trans (leftRegion_union_rightRegion hP y).subset).trans
    (elements_subtreeAt_subset y P)

private theorem rightRegion_subset_elements {P : BinaryTree α} (hP : Ordered P) (y : α) :
    rightRegion P y ⊆ elements P :=
  (Finset.subset_union_right.trans (leftRegion_union_rightRegion hP y).subset).trans
    (elements_subtreeAt_subset y P)

private theorem orderConvex_leftRegion {P : BinaryTree α} (hP : Ordered P) (y : α) :
    OrderConvex (elements P) (leftRegion P y) := by
  intro a ha c hc b hb hab hbc
  have ha' : a ∈ elements (subtreeAt y P) :=
    leftRegion_union_rightRegion hP y ▸ Finset.mem_union_left _ ha
  have hc' : c ∈ elements (subtreeAt y P) :=
    leftRegion_union_rightRegion hP y ▸ Finset.mem_union_left _ hc
  have hb' : b ∈ elements (subtreeAt y P) :=
    orderConvex_elements_subtreeAt hP y a ha' c hc' b hb hab hbc
  rw [← leftRegion_union_rightRegion hP y, Finset.mem_union] at hb'
  exact hb'.resolve_right fun hbr =>
    not_le_of_gt (lt_trans hbc (leftRegion_lt hP hc)) (rightRegion_ge hP hbr)

private theorem orderConvex_rightRegion {P : BinaryTree α} (hP : Ordered P) (y : α) :
    OrderConvex (elements P) (rightRegion P y) := by
  intro a ha c hc b hb hab hbc
  have ha' : a ∈ elements (subtreeAt y P) :=
    leftRegion_union_rightRegion hP y ▸ Finset.mem_union_right _ ha
  have hc' : c ∈ elements (subtreeAt y P) :=
    leftRegion_union_rightRegion hP y ▸ Finset.mem_union_right _ hc
  have hb' : b ∈ elements (subtreeAt y P) :=
    orderConvex_elements_subtreeAt hP y a ha' c hc' b hb hab hbc
  rw [← leftRegion_union_rightRegion hP y, Finset.mem_union] at hb'
  exact hb'.resolve_left fun hbl =>
    not_le_of_gt (lt_of_le_of_lt (rightRegion_ge hP ha) hab) (leftRegion_lt hP hbl).le

/-- If `y₁` is a proper ancestor of `y₂` in `P`, then the entire subtree of `y₂` lies inside
either `leftRegion P y₁` or `rightRegion P y₁`. -/
private theorem subtreeAt_subset_side_of_proper_ancestor {P : BinaryTree α} (hP : Ordered P)
    {y₁ y₂ : α} (hanc : Ancestor P y₁ y₂) (hne : y₁ ≠ y₂) :
    elements (subtreeAt y₂ P) ⊆ leftRegion P y₁ ∨
      elements (subtreeAt y₂ P) ⊆ rightRegion P y₁ := by
  obtain ⟨l, r, hnode⟩ := exists_subtreeAt_node hP (hanc.mem_left hP)
  have hord : Ordered (.node y₁ l r) := hnode ▸ ordered_subtreeAt hP y₁
  have hsub := subtreeAt_subtreeAt hP hanc
  have hy₂ : y₂ ∈ elements (.node y₁ l r) := hnode ▸ hanc
  rcases mem_elements_node.mp hy₂ with rfl | hy₂l | hy₂r
  · exact (hne rfl).elim
  · left
    have hlt : y₂ < y₁ := hord.2.2.1 y₂ hy₂l
    rw [← hsub, hnode, subtreeAt_node_of_lt hlt, leftRegion, hnode]
    exact elements_subtreeAt_subset y₂ l
  · right
    have hgt : y₁ < y₂ := hord.2.2.2 y₂ hy₂r
    rw [← hsub, hnode, subtreeAt_node_of_gt hgt, rightRegion, hnode]
    exact (elements_subtreeAt_subset y₂ r).trans (Finset.subset_insert y₁ _)

/-- Project an access sequence `xs` onto the left (`false`) and right (`true`) regions of `y` in
reference tree `P`, ignoring accesses outside `subtreeAt y P`. -/
@[expose] def regionSides (P : BinaryTree α) (y : α) : List α → List Bool
  | [] => []
  | x :: xs =>
      if x ∈ leftRegion P y then false :: regionSides P y xs
      else if x ∈ rightRegion P y then true :: regionSides P y xs
      else regionSides P y xs

/-- Number of left/right preferred-child interleaves of `xs` at reference node `y` in `P`
([Wilber1989]). -/
@[expose] def interleave (P : BinaryTree α) (y : α) (xs : List α) : ℕ :=
  alternations (regionSides P y xs)

/-- **Wilber's First Lower Bound (Interleave Bound)** ([Wilber1989]): sum of `interleave P y xs`
over all nodes `y` of a static reference BST `P`. -/
@[expose] def wilberFirst (P : BinaryTree α) (xs : List α) : ℕ :=
  ∑ y ∈ elements P, interleave P y xs

/-- When `leftRegion P y = ∅`, all accesses in `subtreeAt y P` fall in `rightRegion P y`, so
`interleave P y xs = 0`. -/
private theorem interleave_eq_zero_of_leftRegion_empty {P : BinaryTree α} {y : α}
    (hL : leftRegion P y = ∅) (xs : List α) : interleave P y xs = 0 := by
  refine alternations_eq_zero_of_all_eq (c := true) fun b hb => ?_
  induction xs with
  | nil => simp [regionSides] at hb
  | cons x xs ih =>
    simp only [regionSides, hL, Finset.notMem_empty, ↓reduceIte] at hb
    split_ifs at hb
    · rcases List.mem_cons.mp hb with rfl | hb
      · rfl
      · exact ih hb
    · exact ih hb

/-! ### Transition Points and Their Three Structural Lemmas -/

/-- Wilber's transition point `tp(y, T)` together with its region side (`false` for `leftRegion`,
`true` for `rightRegion`). Let `v = topNode (elements (subtreeAt y P)) T`; the transition point is
the highest node in `T` of the region opposite to `v`. -/
@[expose] def transitionPoint? (P : BinaryTree α) (y : α) (T : BinaryTree α) :
    Option (α × Bool) :=
  match topNode (elements (subtreeAt y P)) T with
  | none => none
  | some v =>
      if v ∈ leftRegion P y then
        (topNode (rightRegion P y) T).map (·, true)
      else
        (topNode (leftRegion P y) T).map (·, false)

/-- Existence and structural characterization of `transitionPoint? P y T` when `leftRegion P y` is
nonempty. -/
private theorem transitionPoint?_spec {P T : BinaryTree α} (hP : Ordered P) (hT : Ordered T)
    (helem : elements T = elements P) {y : α} (hy : y ∈ elements P)
    (hL : (leftRegion P y).Nonempty) :
    ∃ w s, transitionPoint? P y T = some (w, s) ∧
      w ∈ elements (subtreeAt y P) ∧
      (s = true →
        w ∈ rightRegion P y ∧ (∀ z ∈ rightRegion P y, Ancestor T w z) ∧
        ∃ v ∈ leftRegion P y, Ancestor T v w ∧ v ≠ w) ∧
      (s = false →
        w ∈ leftRegion P y ∧ (∀ z ∈ leftRegion P y, Ancestor T w z) ∧
        ∃ v ∈ rightRegion P y, Ancestor T v w ∧ v ≠ w) := by
  have hR : (rightRegion P y).Nonempty := ⟨y, mem_rightRegion_self hP hy⟩
  have hsub_reg : elements (subtreeAt y P) ⊆ elements T :=
    helem.symm ▸ elements_subtreeAt_subset y P
  have hne_reg : (elements (subtreeAt y P)).Nonempty := ⟨y, mem_elements_subtreeAt_self hP hy⟩
  have hconv_reg : OrderConvex (elements T) (elements (subtreeAt y P)) :=
    helem.symm ▸ orderConvex_elements_subtreeAt hP y
  obtain ⟨v, hv_reg, hv_top, hv_anc⟩ := topNode_eq_some_of_orderConvex hT hsub_reg hne_reg hconv_reg
  by_cases hvL : v ∈ leftRegion P y
  · have hsub_R : rightRegion P y ⊆ elements T := helem.symm ▸ rightRegion_subset_elements hP y
    have hconv_R : OrderConvex (elements T) (rightRegion P y) :=
      helem.symm ▸ orderConvex_rightRegion hP y
    obtain ⟨w, hwR, hw_top, hw_anc⟩ := topNode_eq_some_of_orderConvex hT hsub_R hR hconv_R
    have hw_reg : w ∈ elements (subtreeAt y P) :=
      leftRegion_union_rightRegion hP y ▸ Finset.mem_union_right _ hwR
    have hvw_ne : v ≠ w := fun h =>
      Finset.disjoint_left.mp (disjoint_leftRegion_rightRegion hP y) hvL (h ▸ hwR)
    refine ⟨w, true, ?_, hw_reg, fun _ => ⟨hwR, hw_anc, v, hvL, hv_anc w hw_reg, hvw_ne⟩,
      fun h => Bool.noConfusion h⟩
    simp [transitionPoint?, hv_top, hvL, hw_top]
  · have hvR : v ∈ rightRegion P y := by
      rw [← leftRegion_union_rightRegion hP y, Finset.mem_union] at hv_reg
      exact hv_reg.resolve_left hvL
    have hsub_L : leftRegion P y ⊆ elements T := helem.symm ▸ leftRegion_subset_elements hP y
    have hconv_L : OrderConvex (elements T) (leftRegion P y) :=
      helem.symm ▸ orderConvex_leftRegion hP y
    obtain ⟨w, hwL, hw_top, hw_anc⟩ := topNode_eq_some_of_orderConvex hT hsub_L hL hconv_L
    have hw_reg : w ∈ elements (subtreeAt y P) :=
      leftRegion_union_rightRegion hP y ▸ Finset.mem_union_left _ hwL
    have hvw_ne : v ≠ w := fun h =>
      Finset.disjoint_left.mp (disjoint_leftRegion_rightRegion hP y) (h ▸ hwL) hvR
    refine ⟨w, false, ?_, hw_reg, fun h => Bool.noConfusion h,
      fun _ => ⟨hwL, hw_anc, v, hvR, hv_anc w hw_reg, hvw_ne⟩⟩
    simp [transitionPoint?, hv_top, hvL, hw_top]

/-- **Injectivity of transition points:** Distinct reference nodes `y₁ ≠ y₂` cannot share the same
transition point in any ordered BST `T` on `elements P`. -/
theorem transitionPoint?_inj {P T : BinaryTree α} (hP : Ordered P) (hT : Ordered T)
    (helem : elements T = elements P) {y₁ y₂ w : α} {s₁ s₂ : Bool}
    (hy₁ : y₁ ∈ elements P) (hy₂ : y₂ ∈ elements P)
    (hL₁ : (leftRegion P y₁).Nonempty) (hL₂ : (leftRegion P y₂).Nonempty)
    (h₁ : transitionPoint? P y₁ T = some (w, s₁))
    (h₂ : transitionPoint? P y₂ T = some (w, s₂)) : y₁ = y₂ := by
  by_contra hne
  obtain ⟨w₁, s₁', h1eq, hw₁_reg, h1T, h1F⟩ := transitionPoint?_spec hP hT helem hy₁ hL₁
  obtain ⟨w₂, s₂', h2eq, hw₂_reg, h2T, h2F⟩ := transitionPoint?_spec hP hT helem hy₂ hL₂
  rw [h₁] at h1eq; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1eq)
  rw [h₂] at h2eq; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h2eq)
  have haux : ∀ {a b : α} {sa sb : Bool},
      a ∈ elements P → b ∈ elements P → (leftRegion P a).Nonempty → (leftRegion P b).Nonempty →
      Ancestor P a b → a ≠ b →
      transitionPoint? P a T = some (w, sa) → transitionPoint? P b T = some (w, sb) → False := by
    intro a b sa sb ha hb hLa hLb hab hab_ne hta htb
    obtain ⟨wa, sa', haeq, _, haT, haF⟩ := transitionPoint?_spec hP hT helem ha hLa
    obtain ⟨wb, sb', hbeq, hwb_reg, hbT, hbF⟩ := transitionPoint?_spec hP hT helem hb hLb
    rw [hta] at haeq; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj haeq)
    rw [htb] at hbeq; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbeq)
    have hanc_all : ∀ z ∈ elements (subtreeAt b P), Ancestor T w z := by
      rcases subtreeAt_subset_side_of_proper_ancestor hP hab hab_ne with hsubL | hsubR
      · have hwL : w ∈ leftRegion P a := hsubL hwb_reg
        cases sa with
        | true =>
          exact (Finset.disjoint_left.mp
            (disjoint_leftRegion_rightRegion hP a) hwL (haT rfl).1).elim
        | false => exact fun z hz => (haF rfl).2.1 z (hsubL hz)
      · have hwR : w ∈ rightRegion P a := hsubR hwb_reg
        cases sa with
        | true => exact fun z hz => (haT rfl).2.1 z (hsubR hz)
        | false =>
          exact (Finset.disjoint_left.mp
            (disjoint_leftRegion_rightRegion hP a) (haF rfl).1 hwR).elim
    cases sb with
    | true =>
      obtain ⟨_, _, v, hvL, hvw, hvw_ne⟩ := hbT rfl
      have hv_reg : v ∈ elements (subtreeAt b P) :=
        leftRegion_union_rightRegion hP b ▸ Finset.mem_union_left _ hvL
      exact hvw_ne (Ancestor.antisymm hT hvw (hanc_all v hv_reg))
    | false =>
      obtain ⟨_, _, v, hvR, hvw, hvw_ne⟩ := hbF rfl
      have hv_reg : v ∈ elements (subtreeAt b P) :=
        leftRegion_union_rightRegion hP b ▸ Finset.mem_union_right _ hvR
      exact hvw_ne (Ancestor.antisymm hT hvw (hanc_all v hv_reg))
  rcases ancestor_total_of_common_desc hP hw₁_reg hw₂_reg with h12 | h21
  · exact haux hy₁ hy₂ hL₁ hL₂ h12 hne h₁ h₂
  · exact haux hy₂ hy₁ hL₂ hL₁ h21 (Ne.symm hne) h₂ h₁

/-- **Stability of untouched transition points:** If `transitionPoint? P y T = some (w, s)` and
`w ∉ τ` across an `UntouchedPreserved T T' τ` transition, then
`transitionPoint? P y T' = some (w, s)`. -/
private theorem transitionPoint?_stable {P T T' : BinaryTree α} {τ : Finset α}
    (hP : Ordered P) (hT : Ordered T) (hT' : Ordered T')
    (helem : elements T = elements P) (hpres : UntouchedPreserved T T' τ)
    {y w : α} {s : Bool} (hy : y ∈ elements P) (hL : (leftRegion P y).Nonempty)
    (htp : transitionPoint? P y T = some (w, s)) (hw_not : w ∉ τ) :
    transitionPoint? P y T' = some (w, s) := by
  obtain ⟨w0, s0, h0, hw0_reg, h0T, h0F⟩ := transitionPoint?_spec hP hT helem hy hL
  rw [htp] at h0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h0)
  have hwT : w ∈ elements T := helem.symm ▸ elements_subtreeAt_subset y P hw0_reg
  have hsub_eq : subtreeAt w T' = subtreeAt w T := hpres.subtree_eq w hwT hw_not
  have helem' : elements T' = elements P := hpres.elements_eq.trans helem
  have hsub_reg' : elements (subtreeAt y P) ⊆ elements T' :=
    helem'.symm ▸ elements_subtreeAt_subset y P
  have hne_reg : (elements (subtreeAt y P)).Nonempty := ⟨y, mem_elements_subtreeAt_self hP hy⟩
  have hconv_reg' : OrderConvex (elements T') (elements (subtreeAt y P)) :=
    helem'.symm ▸ orderConvex_elements_subtreeAt hP y
  obtain ⟨v', hv'_reg, hv'_top, hv'_anc⟩ :=
    topNode_eq_some_of_orderConvex hT' hsub_reg' hne_reg hconv_reg'
  cases s with
  | true =>
    obtain ⟨hwR, hw_anc, v, hvL, hvw, hvw_ne⟩ := h0T rfl
    have hw_anc' : ∀ z ∈ rightRegion P y, Ancestor T' w z := fun z hz => by
      rw [Ancestor, hsub_eq]; exact hw_anc z hz
    have htopR' : topNode (rightRegion P y) T' = some w :=
      topNode_eq_some_of_ancestor hT' hwR hw_anc'
    have hv'L : v' ∈ leftRegion P y := by
      rw [← leftRegion_union_rightRegion hP y, Finset.mem_union] at hv'_reg
      refine hv'_reg.resolve_right fun hv'R => ?_
      have hv_reg : v ∈ elements (subtreeAt y P) :=
        leftRegion_union_rightRegion hP y ▸ Finset.mem_union_left _ hvL
      have hw_v' : Ancestor T' w v' := hw_anc' v' hv'R
      have hw_v'T' : Ancestor T' w v := Ancestor.trans hT' hw_v' (hv'_anc v hv_reg)
      have hw_v : Ancestor T w v := by rwa [Ancestor, hsub_eq] at hw_v'T'
      exact hvw_ne (Ancestor.antisymm hT hvw hw_v)
    simp [transitionPoint?, hv'_top, hv'L, htopR']
  | false =>
    obtain ⟨hwL, hw_anc, v, hvR, hvw, hvw_ne⟩ := h0F rfl
    have hw_anc' : ∀ z ∈ leftRegion P y, Ancestor T' w z := fun z hz => by
      rw [Ancestor, hsub_eq]; exact hw_anc z hz
    have htopL' : topNode (leftRegion P y) T' = some w :=
      topNode_eq_some_of_ancestor hT' hwL hw_anc'
    have hv'notL : v' ∉ leftRegion P y := fun hv'L => by
      have hv_reg : v ∈ elements (subtreeAt y P) :=
        leftRegion_union_rightRegion hP y ▸ Finset.mem_union_right _ hvR
      have hw_v' : Ancestor T' w v' := hw_anc' v' hv'L
      have hw_v'T' : Ancestor T' w v := Ancestor.trans hT' hw_v' (hv'_anc v hv_reg)
      have hw_v : Ancestor T w v := by rwa [Ancestor, hsub_eq] at hw_v'T'
      exact hvw_ne (Ancestor.antisymm hT hvw hw_v)
    simp [transitionPoint?, hv'_top, hv'notL, htopL']

/-- **Forced touch on the transition point's side:** Any touched key falling in the region of
`transitionPoint? P y T` forces the transition point itself to be touched. -/
private theorem mem_touched_of_mem_side {P T T' : BinaryTree α} {τ : Finset α}
    (hP : Ordered P) (hT : Ordered T) (helem : elements T = elements P)
    (hpres : UntouchedPreserved T T' τ) {y w x : α} {s : Bool}
    (hy : y ∈ elements P) (hL : (leftRegion P y).Nonempty)
    (htp : transitionPoint? P y T = some (w, s)) (hx : x ∈ τ)
    (hside : (s = true ∧ x ∈ rightRegion P y) ∨ (s = false ∧ x ∈ leftRegion P y)) :
    w ∈ τ := by
  obtain ⟨w0, s0, h0, _, h0T, h0F⟩ := transitionPoint?_spec hP hT helem hy hL
  rw [htp] at h0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h0)
  rcases hside with ⟨rfl, hxR⟩ | ⟨rfl, hxL⟩
  · exact hpres.upper_before w x ((h0T rfl).2.1 x hxR) hx
  · exact hpres.upper_before w x ((h0F rfl).2.1 x hxL) hx

/-! ### 1-Bit Credit Induction and Wilber's First Lower Bound -/

/-- Whether the transition point of `y` in `T` lies in `τ`. -/
private def tpHit (P : BinaryTree α) (y : α) (T : BinaryTree α) (τ : Finset α) : Bool :=
  match transitionPoint? P y T with
  | none => false
  | some (w, _) => decide (w ∈ τ)

private theorem tpHit_eq_true_iff (P : BinaryTree α) (y : α) (T : BinaryTree α) (τ : Finset α) :
    tpHit P y T τ = true ↔ ∃ w s, transitionPoint? P y T = some (w, s) ∧ w ∈ τ := by
  unfold tpHit
  cases h : transitionPoint? P y T with
  | none => simp
  | some p => rcases p with ⟨w, s⟩; simp

/-- Number of steps along a `TouchedExecution` that touch the current transition point of `y`. -/
private def tpTouchCount (P : BinaryTree α) (y : α) {t : BinaryTree α} {xs : List α}
    (e : TouchedExecution t xs) : ℕ :=
  (Finset.univ.filter fun i : Fin xs.length =>
    tpHit P y (e.treeAt i.castSucc) (e.touchedAt i) = true).card

private theorem tpTouchCount_cons (P : BinaryTree α) (y : α) {t t' : BinaryTree α}
    {x : α} {xs : List α} (head : TouchedStep t x t') (tail : TouchedExecution t' xs) :
    tpTouchCount P y (.cons head tail) =
      (if tpHit P y t head.touched = true then 1 else 0) +
        tpTouchCount P y tail := by
  simp only [tpTouchCount, Finset.card_filter, List.length_cons, Fin.sum_univ_succ]
  rfl

/-- 1-bit credit for Wilber's first-bound induction: `1` when the last accessed side of `y`
equals the current transition point's side, `0` otherwise. -/
private def tpCredit (last : Option Bool) (tpSide : Bool) : ℕ :=
  if last = some tpSide then 1 else 0

private theorem alternationsFrom_le_two_mul_tpTouchCount {P : BinaryTree α} (hP : Ordered P)
    {y : α} (hy : y ∈ elements P) (hL : (leftRegion P y).Nonempty)
    {t : BinaryTree α} {xs : List α} (e : TouchedExecution t xs)
    (ht : Ordered t) (helem : elements t = elements P) (last : Option Bool) {w₀ : α} {s₀ : Bool}
    (htp₀ : transitionPoint? P y t = some (w₀, s₀)) :
    alternationsFrom last (regionSides P y xs) ≤
      2 * tpTouchCount P y e + tpCredit last s₀ := by
  induction e generalizing last w₀ s₀ with
  | nil t =>
    simp [regionSides, alternationsFrom, tpTouchCount]
  | cons head tail ih =>
    rename_i t t' x xs
    have ht' : Ordered t' := head.ordered_after
    have helem' : elements t' = elements P := head.preserved.elements_eq.trans helem
    obtain ⟨w₁, s₁, htp₁, _, _, _⟩ := transitionPoint?_spec hP ht' helem' hy hL
    rw [tpTouchCount_cons]
    by_cases htouch : w₀ ∈ head.touched
    · have hex : tpHit P y t head.touched = true :=
        (tpHit_eq_true_iff P y t head.touched).mpr ⟨w₀, s₀, htp₀, htouch⟩
      simp only [hex, ↓reduceIte]
      by_cases hxL : x ∈ leftRegion P y
      · have hih := ih ht' helem' (some false) htp₁
        simp only [regionSides, hxL, ↓reduceIte]
        have hcr : tpCredit (some false) s₁ ≤ 1 := by simp only [tpCredit]; split_ifs <;> omega
        cases last with
        | none => simp only [alternationsFrom]; omega
        | some b =>
          simp only [alternationsFrom]
          split_ifs <;> omega
      · by_cases hxR : x ∈ rightRegion P y
        · have hih := ih ht' helem' (some true) htp₁
          simp only [regionSides, hxL, hxR, ↓reduceIte]
          have hcr : tpCredit (some true) s₁ ≤ 1 := by simp only [tpCredit]; split_ifs <;> omega
          cases last with
          | none => simp only [alternationsFrom]; omega
          | some b =>
            simp only [alternationsFrom]
            split_ifs <;> omega
        · have hih := ih ht' helem' last htp₁
          simp only [regionSides, hxL, hxR, ↓reduceIte]
          have hcr : tpCredit last s₁ ≤ 1 := by simp only [tpCredit]; split_ifs <;> omega
          omega
    · have hno : tpHit P y t head.touched = false := by
        rw [Bool.eq_false_iff]
        intro h
        obtain ⟨w, s, htp_w, hw⟩ := (tpHit_eq_true_iff P y t head.touched).mp h
        rw [htp₀] at htp_w
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj htp_w)
        exact htouch hw
      simp only [hno, Bool.false_eq_true, ↓reduceIte, zero_add]
      have hstab : transitionPoint? P y t' = some (w₀, s₀) :=
        transitionPoint?_stable hP ht ht' helem head.preserved hy hL htp₀ htouch
      by_cases hxL : x ∈ leftRegion P y
      · have hs₀ : s₀ = true := by
          cases hs : s₀ with
          | true => rfl
          | false =>
            exact (htouch (mem_touched_of_mem_side hP ht helem head.preserved hy hL
              (hs ▸ htp₀) head.accessed (.inr ⟨rfl, hxL⟩))).elim
        subst hs₀
        have hih := ih ht' helem' (some false) hstab
        simp only [regionSides, hxL, ↓reduceIte, tpCredit, Option.some.injEq,
          Bool.false_eq_true, ↓reduceIte, add_zero] at hih ⊢
        cases last with
        | none => simp only [alternationsFrom]; omega
        | some b =>
          cases b <;> simp only [alternationsFrom, Option.some.injEq, ne_eq, not_true_eq_false,
            not_false_eq_true, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte] <;> omega
      · by_cases hxR : x ∈ rightRegion P y
        · have hs₀ : s₀ = false := by
            cases hs : s₀ with
            | false => rfl
            | true =>
              exact (htouch (mem_touched_of_mem_side hP ht helem head.preserved hy hL
                (hs ▸ htp₀) head.accessed (.inl ⟨rfl, hxR⟩))).elim
          subst hs₀
          have hih := ih ht' helem' (some true) hstab
          simp only [regionSides, hxL, hxR, ↓reduceIte, tpCredit, Option.some.injEq,
            Bool.true_eq_false, ↓reduceIte, add_zero] at hih ⊢
          cases last with
          | none => simp only [alternationsFrom]; omega
          | some b =>
            cases b <;> simp only [alternationsFrom, Option.some.injEq, ne_eq, not_true_eq_false,
              not_false_eq_true, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte] <;> omega
        · have hih := ih ht' helem' last hstab
          simp only [regionSides, hxL, hxR, ↓reduceIte]
          exact hih

/-- **Wilber's First Lower Bound (Interleave Bound)** ([Wilber1989]) for any touched-subtree
execution: for every static ordered reference BST `P` on the same key set as `T₀`,
`wilberFirst P xs ≤ 2 * e.cost`. -/
theorem wilberFirst_le_two_mul_cost {P T₀ : BinaryTree α} {xs : List α}
    (hP : Ordered P) (hT₀ : Ordered T₀) (helem : elements T₀ = elements P)
    (e : TouchedExecution T₀ xs) :
    wilberFirst P xs ≤ 2 * e.cost := by
  classical
  let intNodes := (elements P).filter fun y => (leftRegion P y).Nonempty
  have hsum_eq : wilberFirst P xs = ∑ y ∈ intNodes, interleave P y xs := by
    rw [wilberFirst, ← Finset.sum_subset
      (Finset.filter_subset (fun y => (leftRegion P y).Nonempty) (elements P))]
    intro y hy hnot
    have hLempty : leftRegion P y = ∅ := by
      rw [Finset.not_nonempty_iff_eq_empty.symm]
      intro hne
      exact hnot (Finset.mem_filter.mpr ⟨hy, hne⟩)
    exact interleave_eq_zero_of_leftRegion_empty hLempty xs
  have hle_touch : wilberFirst P xs ≤ 2 * ∑ y ∈ intNodes, tpTouchCount P y e := by
    rw [hsum_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy => ?_
    obtain ⟨hyP, hLy⟩ := Finset.mem_filter.mp hy
    obtain ⟨w₀, s₀, htp₀, _, _, _⟩ := transitionPoint?_spec hP hT₀ helem hyP hLy
    have hbound := alternationsFrom_le_two_mul_tpTouchCount hP hyP hLy e hT₀ helem none htp₀
    simpa only [alternationsFrom_none_eq, interleave, tpCredit, reduceCtorEq, ↓reduceIte,
      add_zero] using hbound
  have hswap : ∑ y ∈ intNodes, tpTouchCount P y e ≤ e.cost := by
    rw [e.cost_eq_sum]
    simp only [tpTouchCount, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ => ?_
    let T_i := e.treeAt i.castSucc
    have hTi : Ordered T_i := e.ordered_treeAt hT₀ i.castSucc
    have helem_i : elements T_i = elements P := (e.elements_treeAt i.castSucc).trans helem
    let hitY := intNodes.filter fun y => tpHit P y T_i (e.touchedAt i) = true
    rw [← Finset.card_filter]
    let g : α → α := fun y => match transitionPoint? P y T_i with | some (w, _) => w | none => y
    refine Finset.card_le_card_of_injOn g (fun y hy => ?_) (fun y₁ hy₁ y₂ hy₂ heq => ?_)
    · simp only [Finset.mem_coe] at hy ⊢
      obtain ⟨_, hhit⟩ := Finset.mem_filter.mp hy
      obtain ⟨w, s, htp, hw⟩ := (tpHit_eq_true_iff P y T_i (e.touchedAt i)).mp hhit
      simpa only [g, htp] using hw
    · simp only [Finset.mem_coe] at hy₁ hy₂
      obtain ⟨hy₁_int, hhit₁⟩ := Finset.mem_filter.mp hy₁
      obtain ⟨hy₂_int, hhit₂⟩ := Finset.mem_filter.mp hy₂
      obtain ⟨hy₁P, hL₁⟩ := Finset.mem_filter.mp hy₁_int
      obtain ⟨hy₂P, hL₂⟩ := Finset.mem_filter.mp hy₂_int
      obtain ⟨w₁, s₁, htp₁, _⟩ := (tpHit_eq_true_iff P y₁ T_i (e.touchedAt i)).mp hhit₁
      obtain ⟨w₂, s₂, htp₂, _⟩ := (tpHit_eq_true_iff P y₂ T_i (e.touchedAt i)).mp hhit₂
      simp only [g, htp₁, htp₂] at heq
      exact transitionPoint?_inj hP hTi helem_i hy₁P hy₂P hL₁ hL₂ htp₁ (heq ▸ htp₂)
  omega

/-- **Wilber's First Lower Bound (Interleave Bound)** ([Wilber1989]) for touched-node cost of any
pointer-and-rotation `BSTExecution`. -/
theorem wilberFirst_le_two_mul_touchedCost {P T₀ : BinaryTree α} {xs : List α}
    (hP : Ordered P) (hT₀ : Ordered T₀) (helem : elements T₀ = elements P)
    (e : BSTExecution T₀ xs) :
    wilberFirst P xs ≤ 2 * e.touchedCost := by
  simpa only [BSTExecution.cost_toTouchedExecution] using
    wilberFirst_le_two_mul_cost hP hT₀ helem (e.toTouchedExecution hT₀)

/-- **Wilber's First Lower Bound (Interleave Bound)** ([Wilber1989]) for atomic step cost of any
pointer-and-rotation `BSTExecution`. -/
theorem wilberFirst_le_two_mul_stepCost {P T₀ : BinaryTree α} {xs : List α}
    (hP : Ordered P) (hT₀ : Ordered T₀) (helem : elements T₀ = elements P)
    (e : BSTExecution T₀ xs) :
    wilberFirst P xs ≤ 2 * e.stepCost :=
  (wilberFirst_le_two_mul_touchedCost hP hT₀ helem e).trans
    (Nat.mul_le_mul_left 2 e.touchedCost_le_stepCost)

end WilberFirst

/-! ### Bit-Reversal `Ω(m log n)` Lower-Bound Witness -/

section BitReversalWitness

/-- Complete binary search tree of height `d` on keys `{lo + 1, …, lo + 2 ^ d - 1}`. -/
@[expose] def completeBST (lo : ℕ) : ℕ → BinaryTree ℕ
  | 0 => .nil
  | d + 1 => .node (lo + 2 ^ d) (completeBST lo d) (completeBST (lo + 2 ^ d) d)

theorem mem_elements_completeBST (lo d x : ℕ) :
    x ∈ elements (completeBST lo d) ↔ lo < x ∧ x < lo + 2 ^ d := by
  induction d generalizing lo with
  | zero => simp [completeBST, elements]
  | succ d ih =>
    have hpow : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    simp only [completeBST, mem_elements_node, ih, pow_succ]
    omega

theorem ordered_completeBST (lo d : ℕ) : Ordered (completeBST lo d) := by
  induction d generalizing lo with
  | zero => trivial
  | succ d ih =>
    refine ⟨ih lo, ih (lo + 2 ^ d), fun x hx => ?_, fun x hx => ?_⟩
    · exact ((mem_elements_completeBST lo d x).mp hx).2
    · exact ((mem_elements_completeBST (lo + 2 ^ d) d x).mp hx).1

theorem card_elements_completeBST (lo d : ℕ) :
    (elements (completeBST lo d)).card = 2 ^ d - 1 := by
  have heq : elements (completeBST lo d) = Finset.Ioo lo (lo + 2 ^ d) := by
    ext x
    simp [mem_elements_completeBST, Finset.mem_Ioo]
  rw [heq, Nat.card_Ioo]
  omega

/-- Interleave two lists element by element (`[a₀, b₀, a₁, b₁, …]`). -/
@[expose] def zipInterleave {α : Type*} : List α → List α → List α
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => x :: y :: zipInterleave xs ys

/-- `d`-bit reversal of `i` (low `d` bits reversed into MSB-first order). -/
@[expose] def bitRev : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d + 1, i => (i % 2) * 2 ^ d + bitRev d (i / 2)

/-- The `2 ^ d` leaves of `completeBST lo (d + 1)` in bit-reversal order. -/
@[expose] def bitRevLeaves (lo : ℕ) : ℕ → List ℕ
  | 0 => [lo + 1]
  | d + 1 => zipInterleave (bitRevLeaves lo d) (bitRevLeaves (lo + 2 ^ (d + 1)) d)

@[simp] theorem length_zipInterleave {α : Type*} (xs ys : List α) :
    (zipInterleave xs ys).length = xs.length + ys.length := by
  induction xs generalizing ys with
  | nil => simp [zipInterleave]
  | cons x xs ih =>
    cases ys with
    | nil => simp [zipInterleave]
    | cons y ys => simp only [zipInterleave, List.length_cons, ih]; omega

@[simp] theorem length_bitRevLeaves (lo d : ℕ) : (bitRevLeaves lo d).length = 2 ^ d := by
  induction d generalizing lo with
  | zero => rfl
  | succ d ih => simp [bitRevLeaves, ih, pow_succ, mul_two]

private theorem mem_zipInterleave {α : Type*} {xs ys : List α} {z : α} :
    z ∈ zipInterleave xs ys ↔ z ∈ xs ∨ z ∈ ys := by
  induction xs generalizing ys with
  | nil => simp [zipInterleave]
  | cons x xs ih =>
    cases ys with
    | nil => simp [zipInterleave]
    | cons y ys => simp only [zipInterleave, List.mem_cons, ih]; tauto

theorem mem_bitRevLeaves_mem_elements {lo d x : ℕ} (hx : x ∈ bitRevLeaves lo d) :
    x ∈ elements (completeBST lo (d + 1)) := by
  induction d generalizing lo with
  | zero =>
    simp only [bitRevLeaves, List.mem_singleton] at hx
    subst hx
    simp [mem_elements_completeBST]
  | succ d ih =>
    rw [bitRevLeaves, mem_zipInterleave] at hx
    rw [mem_elements_completeBST]
    rcases hx with hL | hR
    · have h := (mem_elements_completeBST lo (d + 1) x).mp (ih hL)
      have hpow : 2 ^ (d + 1) ≤ 2 ^ (d + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · have h := (mem_elements_completeBST (lo + 2 ^ (d + 1)) (d + 1) x).mp (ih hR)
      rw [pow_succ]
      omega

private theorem bitRevLeaves_shift (lo d : ℕ) :
    bitRevLeaves lo d = (bitRevLeaves 0 d).map (lo + ·) := by
  induction d generalizing lo with
  | zero => simp [bitRevLeaves]
  | succ d ih =>
    have hzip : ∀ (xs ys : List ℕ) (f : ℕ → ℕ),
        (zipInterleave xs ys).map f = zipInterleave (xs.map f) (ys.map f) := by
      intro xs
      induction xs with
      | nil => intro ys f; simp [zipInterleave]
      | cons x xs ihx =>
        intro ys f
        cases ys with
        | nil => simp [zipInterleave]
        | cons y ys => simp [zipInterleave, ihx]
    simp only [bitRevLeaves, hzip, ← ih, zero_add]
    congr 1
    rw [ih (lo + 2 ^ (d + 1)), ih (2 ^ (d + 1)), List.map_map]
    refine List.map_congr_left fun a _ => by simp [Nat.add_assoc]

/-- `bitRevLeaves 0 d` lists the `2 ^ d` odd leaves `2 * bitRev d i + 1` for `i = 0, …, 2^d - 1`. -/
theorem bitRevLeaves_eq_map_bitRev (d : ℕ) :
    bitRevLeaves 0 d = (List.range (2 ^ d)).map fun i => 2 * bitRev d i + 1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    refine List.ext_getElem ?_ fun i hi₁ hi₂ => ?_
    · simp [length_bitRevLeaves]
    · have hget_zip : ∀ (xs ys : List ℕ) (k : ℕ) (hlen : xs.length = ys.length)
          (hk : k < (zipInterleave xs ys).length),
          (zipInterleave xs ys)[k] =
            if k % 2 = 0 then xs[k / 2]'(by simp at hk; omega)
            else ys[k / 2]'(by simp at hk; omega) := by
        intro xs
        induction xs with
        | nil =>
          intro ys k hlen hk
          simp only [List.length_nil] at hlen
          have hys : ys = [] := List.eq_nil_of_length_eq_zero hlen.symm
          subst hys; simp [zipInterleave] at hk
        | cons x xs ihx =>
          intro ys k hlen hk
          cases ys with
          | nil => simp at hlen
          | cons y ys =>
            cases k with
            | zero => simp [zipInterleave]
            | succ k =>
              cases k with
              | zero => simp [zipInterleave]
              | succ k =>
                have hk' : k < (zipInterleave xs ys).length := by
                  simp [zipInterleave] at hk ⊢; omega
                have hrec := ihx ys k (by simp at hlen; omega) hk'
                simp only [zipInterleave, List.getElem_cons_succ] at hrec ⊢
                rw [hrec]
                have hmod : (k + 2) % 2 = k % 2 := by omega
                have hdiv : (k + 2) / 2 = k / 2 + 1 := by omega
                split_ifs with h1 h2 h3
                · simp [hdiv]
                · omega
                · omega
                · simp [hdiv]
      simp only [bitRevLeaves] at hi₁ ⊢
      rw [hget_zip _ _ i (by simp) hi₁]
      simp only [zero_add, bitRevLeaves_shift (2 ^ (d + 1)) d, ih, List.getElem_map,
        List.getElem_range, bitRev]
      split_ifs with hmod
      · simp [hmod]
      · have hmod1 : i % 2 = 1 := by omega
        simp only [hmod1, one_mul, pow_succ]
        omega

private theorem regionSides_append {α : Type*} [LinearOrder α]
    (P : BinaryTree α) (y : α) (xs ys : List α) :
    regionSides P y (xs ++ ys) = regionSides P y xs ++ regionSides P y ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, regionSides]
    split_ifs <;> simp [ih]

private theorem alternations_altBool (n : ℕ) :
    alternations (List.replicate n [false, true]).flatten = 2 * n - 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append,
        alternations_cons_cons, ne_eq, Bool.false_eq_true, not_false_eq_true, ↓reduceIte,
        Bool.true_eq_false] at ih ⊢
      omega

private theorem regionSides_zipInterleave_root {lo d : ℕ} {xs ys : List ℕ}
    (hlen : xs.length = ys.length)
    (hxs : ∀ x ∈ xs, x ∈ elements (completeBST lo (d + 1)))
    (hys : ∀ y ∈ ys, y ∈ elements (completeBST (lo + 2 ^ (d + 1)) (d + 1))) :
    regionSides (completeBST lo (d + 2)) (lo + 2 ^ (d + 1)) (zipInterleave xs ys) =
      (List.replicate xs.length [false, true]).flatten := by
  have hroot : subtreeAt (lo + 2 ^ (d + 1)) (completeBST lo (d + 2)) =
      completeBST lo (d + 2) := by
    simp [completeBST, subtreeAt]
  have hL : leftRegion (completeBST lo (d + 2)) (lo + 2 ^ (d + 1)) =
      elements (completeBST lo (d + 1)) := by
    rw [leftRegion, hroot]; rfl
  have hR : rightRegion (completeBST lo (d + 2)) (lo + 2 ^ (d + 1)) =
      Insert.insert (lo + 2 ^ (d + 1)) (elements (completeBST (lo + 2 ^ (d + 1)) (d + 1))) := by
    rw [rightRegion, hroot]; rfl
  induction xs generalizing ys with
  | nil =>
    have hys' : ys = [] := List.eq_nil_of_length_eq_zero hlen.symm
    subst hys'; rfl
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hxL : x ∈ leftRegion (completeBST lo (d + 2)) (lo + 2 ^ (d + 1)) :=
        hL ▸ hxs x List.mem_cons_self
      have hy_notL : y ∉ leftRegion (completeBST lo (d + 2)) (lo + 2 ^ (d + 1)) := by
        rw [hL, mem_elements_completeBST]
        have hy := (mem_elements_completeBST _ _ y).mp (hys y List.mem_cons_self)
        omega
      have hyR : y ∈ rightRegion (completeBST lo (d + 2)) (lo + 2 ^ (d + 1)) :=
        hR ▸ Finset.mem_insert_of_mem (hys y List.mem_cons_self)
      simp only [zipInterleave, regionSides, hxL, hy_notL, hyR, ↓reduceIte, List.length_cons,
        List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append]
      rw [ih (by simp at hlen; omega)
        (fun a ha => hxs a (List.mem_cons_of_mem x ha))
        (fun b hb => hys b (List.mem_cons_of_mem y hb))]

private theorem regionSides_zipInterleave_left {lo d : ℕ} {z : ℕ}
    (hz : z ∈ elements (completeBST lo (d + 1))) {xs ys : List ℕ}
    (hys : ∀ y ∈ ys, y ∈ elements (completeBST (lo + 2 ^ (d + 1)) (d + 1))) :
    regionSides (completeBST lo (d + 2)) z (zipInterleave xs ys) =
      regionSides (completeBST lo (d + 1)) z xs := by
  have hz_lt : z < lo + 2 ^ (d + 1) := ((mem_elements_completeBST lo (d + 1) z).mp hz).2
  have hsub_eq : subtreeAt z (completeBST lo (d + 2)) = subtreeAt z (completeBST lo (d + 1)) := by
    simp [completeBST, subtreeAt_node_of_lt hz_lt]
  have hL_eq : leftRegion (completeBST lo (d + 2)) z = leftRegion (completeBST lo (d + 1)) z := by
    simp [leftRegion, hsub_eq]
  have hR_eq : rightRegion (completeBST lo (d + 2)) z = rightRegion (completeBST lo (d + 1)) z := by
    simp [rightRegion, hsub_eq]
  have hy_out : ∀ y ∈ ys,
      y ∉ leftRegion (completeBST lo (d + 1)) z ∧ y ∉ rightRegion (completeBST lo (d + 1)) z := by
    intro y hy
    have hge := ((mem_elements_completeBST _ _ y).mp (hys y hy)).1
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := ((mem_elements_completeBST lo (d + 1) y).mp
        (leftRegion_subset_elements (ordered_completeBST lo (d + 1)) z h)).2
      omega
    · have := ((mem_elements_completeBST lo (d + 1) y).mp
        (rightRegion_subset_elements (ordered_completeBST lo (d + 1)) z h)).2
      omega
  have hrec : ∀ (l₁ l₂ : List ℕ),
      (∀ y ∈ l₂, y ∉ leftRegion (completeBST lo (d + 1)) z ∧
        y ∉ rightRegion (completeBST lo (d + 1)) z) →
      regionSides (completeBST lo (d + 1)) z (zipInterleave l₁ l₂) =
        regionSides (completeBST lo (d + 1)) z l₁ := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ hl₂
      simp only [zipInterleave, regionSides]
      induction l₂ with
      | nil => rfl
      | cons y l₂ ih2 =>
        obtain ⟨h1, h2⟩ := hl₂ y List.mem_cons_self
        simp only [regionSides, h1, h2, ↓reduceIte]
        exact ih2 fun b hb => hl₂ b (List.mem_cons_of_mem y hb)
    | cons x l₁ ih1 =>
      intro l₂ hl₂
      cases l₂ with
      | nil => simp [zipInterleave]
      | cons y l₂ =>
        obtain ⟨hy1, hy2⟩ := hl₂ y List.mem_cons_self
        simp only [zipInterleave, regionSides, hy1, hy2, ↓reduceIte]
        split_ifs <;> simp [ih1 l₂ fun b hb => hl₂ b (List.mem_cons_of_mem y hb)]
  have hcongr : ∀ l, regionSides (completeBST lo (d + 2)) z l =
      regionSides (completeBST lo (d + 1)) z l := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ihl => simp only [regionSides, hL_eq, hR_eq, ihl]
  rw [hcongr, hrec xs ys hy_out]

private theorem regionSides_zipInterleave_right {lo d : ℕ} {z : ℕ}
    (hz : z ∈ elements (completeBST (lo + 2 ^ (d + 1)) (d + 1))) {xs ys : List ℕ}
    (hxs : ∀ x ∈ xs, x ∈ elements (completeBST lo (d + 1))) :
    regionSides (completeBST lo (d + 2)) z (zipInterleave xs ys) =
      regionSides (completeBST (lo + 2 ^ (d + 1)) (d + 1)) z ys := by
  have hz_gt : lo + 2 ^ (d + 1) < z := ((mem_elements_completeBST _ _ z).mp hz).1
  have hsub_eq : subtreeAt z (completeBST lo (d + 2)) =
      subtreeAt z (completeBST (lo + 2 ^ (d + 1)) (d + 1)) := by
    simp [completeBST, subtreeAt_node_of_gt hz_gt]
  have hL_eq : leftRegion (completeBST lo (d + 2)) z =
      leftRegion (completeBST (lo + 2 ^ (d + 1)) (d + 1)) z := by
    simp [leftRegion, hsub_eq]
  have hR_eq : rightRegion (completeBST lo (d + 2)) z =
      rightRegion (completeBST (lo + 2 ^ (d + 1)) (d + 1)) z := by
    simp [rightRegion, hsub_eq]
  have hx_out : ∀ x ∈ xs,
      x ∉ leftRegion (completeBST (lo + 2 ^ (d + 1)) (d + 1)) z ∧
      x ∉ rightRegion (completeBST (lo + 2 ^ (d + 1)) (d + 1)) z := by
    intro x hx
    have hlt := ((mem_elements_completeBST lo (d + 1) x).mp (hxs x hx)).2
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := ((mem_elements_completeBST _ _ x).mp
        (leftRegion_subset_elements (ordered_completeBST (lo + 2 ^ (d + 1)) (d + 1)) z h)).1
      omega
    · have := ((mem_elements_completeBST _ _ x).mp
        (rightRegion_subset_elements (ordered_completeBST (lo + 2 ^ (d + 1)) (d + 1)) z h)).1
      omega
  have hrec : ∀ (l₁ l₂ : List ℕ),
      (∀ x ∈ l₁, x ∉ leftRegion (completeBST (lo + 2 ^ (d + 1)) (d + 1)) z ∧
        x ∉ rightRegion (completeBST (lo + 2 ^ (d + 1)) (d + 1)) z) →
      regionSides (completeBST (lo + 2 ^ (d + 1)) (d + 1)) z (zipInterleave l₁ l₂) =
        regionSides (completeBST (lo + 2 ^ (d + 1)) (d + 1)) z l₂ := by
    intro l₁
    induction l₁ with
    | nil => intro l₂ _; rfl
    | cons x l₁ ih1 =>
      intro l₂ hl₁
      obtain ⟨hx1, hx2⟩ := hl₁ x List.mem_cons_self
      cases l₂ with
      | nil =>
        have hzn : zipInterleave l₁ [] = l₁ := by cases l₁ <;> rfl
        simp only [zipInterleave, regionSides, hx1, hx2, ↓reduceIte]
        rw [← hzn]
        exact ih1 [] fun a ha => hl₁ a (List.mem_cons_of_mem x ha)
      | cons y l₂ =>
        simp only [zipInterleave, regionSides, hx1, hx2, ↓reduceIte]
        split_ifs <;> simp [ih1 l₂ fun a ha => hl₁ a (List.mem_cons_of_mem x ha)]
  have hcongr : ∀ l, regionSides (completeBST lo (d + 2)) z l =
      regionSides (completeBST (lo + 2 ^ (d + 1)) (d + 1)) z l := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ihl => simp only [regionSides, hL_eq, hR_eq, ihl]
  rw [hcongr, hrec xs ys hx_out]

private theorem regionSides_replicate {α : Type*} [LinearOrder α]
    (P : BinaryTree α) (y : α) (r : ℕ) (xs : List α) :
    regionSides P y (List.replicate r xs).flatten =
      (List.replicate r (regionSides P y xs)).flatten := by
  induction r with
  | zero => rfl
  | succ r ih => simp [List.replicate_succ, regionSides_append, ih]

/-- Exact evaluation of Wilber's first lower bound on the `r`-fold repeated bit-reversal access
sequence `(List.replicate r (bitRevLeaves lo d)).flatten` with reference tree
`completeBST lo (d + 1)` (`r ≥ 1`): `wilberFirst = d * r * 2 ^ d - (2 ^ d - 1)`. -/
theorem wilberFirst_completeBST_replicate_bitRevLeaves (lo d r : ℕ) (hr : 1 ≤ r) :
    wilberFirst (completeBST lo (d + 1)) (List.replicate r (bitRevLeaves lo d)).flatten =
      d * r * 2 ^ d - (2 ^ d - 1) := by
  induction d generalizing lo with
  | zero =>
    have helem : elements (completeBST lo 1) = {lo + 1} := by
      simp [completeBST, elements]
    have hL : leftRegion (completeBST lo 1) (lo + 1) = ∅ := by
      simp [leftRegion, completeBST, subtreeAt, elements]
    simp [wilberFirst, helem, interleave_eq_zero_of_leftRegion_empty hL]
  | succ d ih =>
    set P := completeBST lo (d + 2)
    set L := completeBST lo (d + 1)
    set R := completeBST (lo + 2 ^ (d + 1)) (d + 1)
    set root := lo + 2 ^ (d + 1)
    have hordP : Ordered P := ordered_completeBST lo (d + 2)
    have hsum : wilberFirst P (List.replicate r (bitRevLeaves lo (d + 1))).flatten =
        interleave P root (List.replicate r (bitRevLeaves lo (d + 1))).flatten +
          (∑ z ∈ elements L,
            interleave P z (List.replicate r (bitRevLeaves lo (d + 1))).flatten) +
          (∑ z ∈ elements R,
            interleave P z (List.replicate r (bitRevLeaves lo (d + 1))).flatten) := by
      rw [wilberFirst]
      change ∑ y ∈ Insert.insert root (elements L ∪ elements R), _ = _
      rw [Finset.sum_insert hordP.notMem_elements_union,
        Finset.sum_union hordP.disjoint_elements, add_assoc]
    have hrep_mul : ∀ (a b : ℕ) (l : List Bool),
        (List.replicate a (List.replicate b l).flatten).flatten =
          (List.replicate (a * b) l).flatten := by
      intro a b l
      induction a with
      | zero => simp
      | succ a iha =>
        rw [List.replicate_succ, List.flatten_cons, iha, Nat.succ_mul, Nat.add_comm (a * b) b,
          List.replicate_add, List.flatten_append]
    have hroot_inter : interleave P root (List.replicate r (bitRevLeaves lo (d + 1))).flatten =
        r * 2 ^ (d + 1) - 1 := by
      rw [interleave, regionSides_replicate, bitRevLeaves,
        regionSides_zipInterleave_root (by simp)
          (fun _ hx => mem_bitRevLeaves_mem_elements hx)
          (fun _ hy => mem_bitRevLeaves_mem_elements hy),
        length_bitRevLeaves, hrep_mul, alternations_altBool, pow_succ]
      ring_nf
    have hL_sum : ∑ z ∈ elements L,
          interleave P z (List.replicate r (bitRevLeaves lo (d + 1))).flatten =
        wilberFirst L (List.replicate r (bitRevLeaves lo d)).flatten := by
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [interleave, interleave, regionSides_replicate, regionSides_replicate, bitRevLeaves,
        regionSides_zipInterleave_left hz (fun _ hy => mem_bitRevLeaves_mem_elements hy)]
    have hR_sum : ∑ z ∈ elements R,
          interleave P z (List.replicate r (bitRevLeaves lo (d + 1))).flatten =
        wilberFirst R (List.replicate r (bitRevLeaves (lo + 2 ^ (d + 1)) d)).flatten := by
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [interleave, interleave, regionSides_replicate, regionSides_replicate, bitRevLeaves,
        regionSides_zipInterleave_right hz (fun _ hx => mem_bitRevLeaves_mem_elements hx)]
    rw [hsum, hroot_inter, hL_sum, hR_sum, ih lo, ih (lo + 2 ^ (d + 1))]
    have hpow_pos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have hge1 : 2 ^ d - 1 ≤ d * r * 2 ^ d := by
      cases d with
      | zero => simp
      | succ d' =>
        have h1 : 1 ≤ (d' + 1) * r := Nat.mul_pos (Nat.succ_pos _) hr
        have h2 : 1 * 2 ^ (d' + 1) ≤ (d' + 1) * r * 2 ^ (d' + 1) := Nat.mul_le_mul_right _ h1
        omega
    have hge2 : 1 ≤ r * 2 ^ (d + 1) := Nat.mul_pos hr (Nat.pos_of_ne_zero (by positivity))
    have hexpand : (d + 1) * r * 2 ^ (d + 1) = r * 2 ^ (d + 1) + 2 * (d * r * 2 ^ d) := by
      rw [pow_succ]; ring
    have hpow2 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; ring
    omega

/-- **`Ω(m log n)` BST lower bound via bit-reversal accesses** ([Wilber1989]): for any `d ≥ 1`,
`r ≥ 1`, any ordered initial BST `T₀` on `{1, …, 2^(d + 1) - 1}` (`n = 2^(d + 1) - 1` keys), and
any pointer-and-rotation execution `e` serving the `m = r * 2^d` bit-reversal accesses
`(List.replicate r (bitRevLeaves 0 d)).flatten`,
`d * m - (2^d - 1) ≤ 2 * e.stepCost`. -/
theorem bitRev_stepCost_lower_bound {d r : ℕ} (hr : 1 ≤ r) {T₀ : BinaryTree ℕ}
    (hT₀ : Ordered T₀) (helem : elements T₀ = elements (completeBST 0 (d + 1)))
    (e : BSTExecution T₀ (List.replicate r (bitRevLeaves 0 d)).flatten) :
    d * (r * 2 ^ d) - (2 ^ d - 1) ≤ 2 * e.stepCost := by
  have h := wilberFirst_le_two_mul_stepCost (ordered_completeBST 0 (d + 1)) hT₀ helem e
  rw [wilberFirst_completeBST_replicate_bitRevLeaves 0 d r hr] at h
  simpa only [Nat.mul_assoc] using h

end BitReversalWitness

end Cslib.DataStructure.SplayTree
