/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Set.Disjoint

/-!
# Static reservations from hierarchical session identifiers

A deployment chooses a root and a type of child labels. The root is a separate field,
so different roots cannot overlap even when one root's bit string prefixes another's.
Below a common root, extending an existing path stays inside that path's subtree.
Siblings with distinct labels have disjoint subtrees.

## Main results

* `disjoint_subtree_iff` characterizes disjointness by excluding either ancestry relation.
* `disjoint_children` separates the two subtrees below different child labels.

For `AuthEmulatesWithin.compose`, a component need only bound its actual reservation by
the corresponding subtree. These lemmas concern logical paths. Any encoding or compression
of these paths into positions of a concrete setup has its own separation obligation.
-/

public section

namespace Cslib.Crypto.Protocols.UC.GlobalPort

/-- One root per deployment, followed by the child labels in order from the root. -/
structure SessionPath (Root Label : Type) where
  /-- Identifier shared by one deployment. -/
  root : Root
  /-- Child names, starting at the root. -/
  labels : List Label
  deriving DecidableEq

namespace SessionPath

variable {Root Label : Type} {p q : SessionPath Root Label}

/-- The child labeled `i` of an existing path. -/
@[expose] def child (p : SessionPath Root Label) (i : Label) : SessionPath Root Label :=
  ⟨p.root, p.labels ++ [i]⟩

/-- A path reserves itself and all extensions in its own deployment. -/
@[expose] def subtree (p : SessionPath Root Label) : Set (SessionPath Root Label) :=
  {q | p.root = q.root ∧ p.labels <+: q.labels}

/-- Reserving a subtree includes its root. -/
@[simp] theorem mem_subtree (p : SessionPath Root Label) : p ∈ subtree p :=
  ⟨rfl, List.prefix_refl _⟩

/-- A component can pass a descendant's reservation up to its parent. -/
theorem subtree_subset (h : q ∈ subtree p) : subtree q ⊆ subtree p :=
  fun _ hx => ⟨h.1.trans hx.1, h.2.trans hx.2⟩

/-- Child reservations stay within the parent's allocation. -/
theorem subtree_child_subset (p : SessionPath Root Label) (i : Label) :
    subtree (child p i) ⊆ subtree p :=
  subtree_subset ⟨rfl, [i], rfl⟩

/-- Distinct names alone do not suffice. Neither may be an ancestor of the other. -/
theorem disjoint_subtree_iff :
    Disjoint (subtree p) (subtree q) ↔ p ∉ subtree q ∧ q ∉ subtree p := by
  refine ⟨fun h => ⟨Set.disjoint_left.mp h (mem_subtree p),
    Set.disjoint_left.mp h.symm (mem_subtree q)⟩,
    fun ⟨hp, hq⟩ => Set.disjoint_left.mpr fun _ hr hs => ?_⟩
  rcases List.prefix_or_prefix_of_prefix hr.2 hs.2 with h | h
  · exact hq ⟨hr.1.trans hs.1.symm, h⟩
  · exact hp ⟨hs.1.trans hr.1.symm, h⟩

/-- Independent deployments only need to separate their roots. -/
theorem disjoint_of_root_ne (h : p.root ≠ q.root) : Disjoint (subtree p) (subtree q) :=
  Set.disjoint_left.mpr fun _ hp hq => h (hp.1.trans hq.1.symm)

private theorem child_not_mem (p : SessionPath Root Label) {i j : Label} (h : i ≠ j) :
    p.child i ∉ (p.child j).subtree := by
  rintro ⟨_, xs, hx⟩
  simp only [child, List.append_assoc, List.cons_append, List.nil_append,
    List.append_cancel_left_eq, List.cons.injEq] at hx
  exact h hx.1.symm

/-- Distinct child labels separate every pair of descendants, at any depths. -/
theorem disjoint_children (p : SessionPath Root Label) {i j : Label} (h : i ≠ j) :
    Disjoint (subtree (child p i)) (subtree (child p j)) :=
  disjoint_subtree_iff.mpr ⟨child_not_mem p h, child_not_mem p h.symm⟩

end SessionPath

end Cslib.Crypto.Protocols.UC.GlobalPort
