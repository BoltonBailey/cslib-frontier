/-
Copyright (c) 2026 Jesse Alama, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Alama, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
import CslibFrontier.Foundations.Data.List.FoldMax

/-!
# Generic multi-way node lemmas

Tree-independent structural, height, entry-sublist, and Boolean-checker lemmas for multi-way
search tree nodes represented as a first child `first : T` followed by a list `rest : List E` of
branch entries projecting to children via `child : E → T`. Both `Cslib.DataStructure.BTree` and
`Cslib.DataStructure.BPlusTree` instantiate these lemmas without depending on one another.

## Main results

* `Cslib.DataStructure.MultiWay.forall_mem_children`: lift a property from `first` and `rest` to
  `first :: rest.map child`.
* `Cslib.DataStructure.MultiWay.sizeOf_lt_of_mem_children`: structural decrease from a node to any
  of its children.
* `Cslib.DataStructure.MultiWay.sublist_entries_of_mem_children`: child entries form a sublist of
  concatenated node entries.
* `Cslib.DataStructure.MultiWay.height_succ_le_nodeHeight_of_mem_children`,
  `Cslib.DataStructure.MultiWay.nodeHeight_eq_succ_of_forall_eq`,
  `Cslib.DataStructure.MultiWay.height_succ_eq_nodeHeight_of_mem_children`,
  `Cslib.DataStructure.MultiWay.nodeHeight_map_eq`: multi-way node height bounds, equal-height
  collapse, and map preservation.
* `Cslib.DataStructure.MultiWay.nodeOccupied_bool_iff`,
  `Cslib.DataStructure.MultiWay.nodeBalanced_bool_iff`: Boolean checker reflection for occupancy
  and balance.
-/

public section

namespace Cslib.DataStructure.MultiWay

section Node

variable {T : Type*} {E : Type*} {child : E → T}

/-- A property holding for a node's first child and every child among its branch entries holds for
every element of `first :: rest.map child`. -/
theorem forall_mem_children {P : T → Prop} {first c : T} {rest : List E}
    (hf : P first) (hr : ∀ e ∈ rest, P (child e)) (hc : c ∈ first :: rest.map child) : P c :=
  List.forall_mem_cons.2 ⟨hf, List.forall_mem_map.2 hr⟩ c hc

/-- Every child of a multi-way node is structurally smaller than the node whenever the first child
and branch list are smaller than the node and each entry is larger than its child. -/
theorem sizeOf_lt_of_mem_children [SizeOf T] [SizeOf E] {first c : T} {rest : List E}
    {nodeSize : ℕ} (hfirst : sizeOf first < nodeSize) (hrest : sizeOf rest < nodeSize)
    (hchild : ∀ e ∈ rest, sizeOf (child e) < sizeOf e) (hc : c ∈ first :: rest.map child) :
    sizeOf c < nodeSize :=
  forall_mem_children (P := fun x => sizeOf x < nodeSize) (child := child) hfirst
    (fun e he => ((hchild e he).trans (List.sizeOf_lt_of_mem he)).trans hrest) hc

/-- The entries of any child of a multi-way node form a sublist of the node's entries when each
branch entry contributes a list containing its child's entries as a sublist. -/
theorem sublist_entries_of_mem_children {γ : Type*} (toEntries : T → List γ)
    (entryEntries : E → List γ) {first c : T} {rest : List E}
    (hsub : ∀ e ∈ rest, (toEntries (child e)).Sublist (entryEntries e))
    (hc : c ∈ first :: rest.map child) :
    (toEntries c).Sublist (toEntries first ++ rest.flatMap entryEntries) :=
  forall_mem_children (P := fun x => (toEntries x).Sublist _) (child := child)
    (List.sublist_append_left _ _) (fun e he =>
      ((hsub e he).trans (List.flatMap_def.symm ▸
        List.sublist_flatten_of_mem (List.mem_map_of_mem (f := entryEntries) he))).trans
        (List.sublist_append_right _ _)) hc

/-- Every child of a multi-way node has height strictly below the node's height. -/
theorem height_succ_le_nodeHeight_of_mem_children (h : T → ℕ) {first c : T} {rest : List E}
    (hc : c ∈ first :: rest.map child) :
    h c + 1 ≤ max (h first + 1) ((rest.map fun e => h (child e) + 1).foldr max 0) :=
  forall_mem_children (P := fun x => h x + 1 ≤ _) (child := child) (le_max_left _ _)
    (fun e he =>
      ((List.foldr_map_max_le_iff (fun x : E => h (child x) + 1)).1 le_rfl e he).trans
        (le_max_right _ _)) hc

/-- A multi-way node whose branch children all share the height of its first child has height one
more than its first child. -/
theorem nodeHeight_eq_succ_of_forall_eq (h : T → ℕ) {first : T} {rest : List E}
    (heq : ∀ e ∈ rest, h (child e) = h first) :
    max (h first + 1) ((rest.map fun e => h (child e) + 1).foldr max 0) = h first + 1 :=
  max_eq_left ((List.foldr_map_max_le_iff _).2 fun e he => Nat.succ_le_succ (heq e he).le)

/-- Every child of an equal-height multi-way node has height exactly one less than the node. -/
theorem height_succ_eq_nodeHeight_of_mem_children (h : T → ℕ) {first c : T} {rest : List E}
    (heq : ∀ e ∈ rest, h (child e) = h first) (hc : c ∈ first :: rest.map child) :
    h c + 1 = max (h first + 1) ((rest.map fun e => h (child e) + 1).foldr max 0) :=
  (forall_mem_children (P := fun x => h x + 1 = h first + 1) (child := child) rfl
    (fun e he => congrArg (· + 1) (heq e he)) hc).trans
    (nodeHeight_eq_succ_of_forall_eq (child := child) h heq).symm

/-- Mapping over the entries of a multi-way node preserves node height whenever every child's
height is preserved. -/
theorem nodeHeight_map_eq {T₁ T₂ E₁ E₂ : Type*} {child₁ : E₁ → T₁} {child₂ : E₂ → T₂}
    {h₁ : T₁ → ℕ} {h₂ : T₂ → ℕ} {f : E₁ → E₂} {first₁ : T₁} {first₂ : T₂} {rest : List E₁}
    (hf : h₂ first₂ = h₁ first₁) (hr : ∀ e ∈ rest, h₂ (child₂ (f e)) = h₁ (child₁ e)) :
    max (h₂ first₂ + 1) (((rest.map f).map fun e => h₂ (child₂ e) + 1).foldr max 0) =
      max (h₁ first₁ + 1) ((rest.map fun e => h₁ (child₁ e) + 1).foldr max 0) := by
  rw [hf, List.map_map]
  exact congrArg _
    (congrArg (List.foldr max 0) (List.map_congr_left fun e he => congrArg (· + 1) (hr e he)))

/-- The Boolean occupancy check at a multi-way node decides the occupancy bounds and recursive
child occupancy. -/
theorem nodeOccupied_bool_iff {occ : T → Bool} {Occ : T → Prop} {t : ℕ}
    {first : T} {rest : List E}
    (ih₁ : occ first = true ↔ Occ first)
    (ih₂ : ∀ e ∈ rest, occ (child e) = true ↔ Occ (child e)) :
    (decide (t - 1 ≤ rest.length) && decide (rest.length ≤ 2 * t - 1) &&
        occ first && rest.all fun e => occ (child e)) = true ↔
      t - 1 ≤ rest.length ∧ rest.length ≤ 2 * t - 1 ∧
        Occ first ∧ ∀ e ∈ rest, Occ (child e) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, ih₁, and_assoc]
  exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    forall₂_congr ih₂

/-- The Boolean balance check at a multi-way node decides recursive child balance and equal
child height. -/
theorem nodeBalanced_bool_iff {bal : T → Bool} {Bal : T → Prop} {h : T → ℕ}
    {first : T} {rest : List E}
    (ih₁ : bal first = true ↔ Bal first)
    (ih₂ : ∀ e ∈ rest, bal (child e) = true ↔ Bal (child e)) :
    (bal first && rest.all fun e => bal (child e) && h (child e) == h first) = true ↔
      Bal first ∧ (∀ e ∈ rest, Bal (child e)) ∧ ∀ e ∈ rest, h (child e) = h first := by
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, ih₁]
  exact ⟨fun ⟨h₁, h₂⟩ => ⟨h₁, fun e he => (ih₂ e he).1 (h₂ e he).1, fun e he => (h₂ e he).2⟩,
    fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, fun e he => ⟨(ih₂ e he).2 (h₂ e he), h₃ e he⟩⟩⟩

end Node

end Cslib.DataStructure.MultiWay
