/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger, Jonathan Katz
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.List.Sort

/-!
# Insertion, erasure, and rank in sorted lists

In a list `l` sorted by `(· ≤ ·)` over a linear order, the rank `l.countP (· < a)` of `a` gives
the exact split position at which `List.orderedInsert (· ≤ ·) a l` inserts `a` and at which
`l.erase a` removes `a` when `a ∈ l`, and characterizes the indices `i` whose entry satisfies
`l[i] < a`.

`List.insertSortedUnique` inserts into a strictly increasing list, skipping an equal entry.

## Main results

* `List.Pairwise.insertSortedUnique`: insertion without repetition preserves strict ordering.
* `List.Pairwise.orderedInsert_eq_take_append_drop`: in a sorted list, `orderedInsert (· ≤ ·) a l`
  splits `l` at `l.countP (· < a)` into `l.take k ++ a :: l.drop k`.
* `List.Pairwise.erase_eq_take_append_drop`: in a sorted list containing `a`, `l.erase a` splits
  `l` at `k = l.countP (· < a)` into `l.take k ++ l.drop (k + 1)`.
* `List.Pairwise.getElem_lt_iff_lt_countP`: in a sorted list, `l[i] < a ↔ i < l.countP (· < a)`.
-/

public section

namespace List

/-- Insert `x` before the first larger entry, or keep the list if the first entry at least
`x` equals `x`. On a strictly increasing list, this inserts without repetition. -/
@[expose] def insertSortedUnique {α : Type*} [LinearOrder α] (x : α) : List α → List α
  | [] => [x]
  | y :: ys =>
    if x < y then x :: y :: ys
    else if x = y then y :: ys
    else y :: insertSortedUnique x ys

/-- The result contains the inserted element and every original entry. -/
theorem mem_insertSortedUnique {α : Type*} [LinearOrder α] (x z : α) (l : List α) :
    z ∈ insertSortedUnique x l ↔ z = x ∨ z ∈ l := by
  induction l with
  | nil => simp [insertSortedUnique]
  | cons y ys ih =>
    simp only [insertSortedUnique]
    split_ifs with hlt heq
    · simp
    · subst heq
      simp only [mem_cons]
      tauto
    · simp only [mem_cons, ih]
      tauto

/-- This insertion adds at most one list entry. -/
theorem length_insertSortedUnique_le {α : Type*} [LinearOrder α] (x : α) (l : List α) :
    (insertSortedUnique x l).length ≤ l.length + 1 := by
  induction l with
  | nil => simp [insertSortedUnique]
  | cons y ys ih =>
    simp only [insertSortedUnique]
    split_ifs <;> simp only [length_cons] <;> omega

/-- Inserting without repetition into a strictly increasing list preserves strict order. -/
theorem Pairwise.insertSortedUnique {α : Type*} [LinearOrder α] {l : List α}
    (hl : l.Pairwise (· < ·)) (x : α) : (List.insertSortedUnique x l).Pairwise (· < ·) := by
  induction l with
  | nil => simp [List.insertSortedUnique]
  | cons y ys ih =>
    obtain ⟨hy, hys⟩ := pairwise_cons.mp hl
    simp only [List.insertSortedUnique]
    split_ifs with hlt heq
    · exact pairwise_cons.mpr ⟨fun z hz => (mem_cons.mp hz).elim
        (fun h => h ▸ hlt) (fun h => hlt.trans (hy z h)), hl⟩
    · exact hl
    · exact pairwise_cons.mpr ⟨fun z hz => (mem_insertSortedUnique x z ys).mp hz |>.elim
        (fun h => h ▸ lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)) (hy z), ih hys⟩

private theorem countP_lt_eq_zero {α : Type*} [LinearOrder α] {l : List α} {a : α}
    (h : ∀ y ∈ l, a ≤ y) : l.countP (· < a) = 0 :=
  countP_eq_zero.mpr fun y hy => by simp [not_lt.mpr (h y hy)]

/-- In a list sorted by `(· ≤ ·)`, `orderedInsert (· ≤ ·) a l` inserts `a` immediately after the
prefix of length `l.countP (· < a)` consisting of elements strictly smaller than `a`. -/
theorem Pairwise.orderedInsert_eq_take_append_drop {α : Type*} [LinearOrder α] {l : List α}
    (hl : l.Pairwise (· ≤ ·)) (a : α) :
    l.orderedInsert (· ≤ ·) a = l.take (l.countP (· < a)) ++ a :: l.drop (l.countP (· < a)) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hx, hl'⟩ := pairwise_cons.mp hl
    by_cases hax : a ≤ x
    · simp [hax, not_lt.mpr hax, countP_lt_eq_zero fun y hy => hax.trans (hx y hy)]
    · simp [hax, lt_of_not_ge hax, ih hl']

/-- In a list sorted by `(· ≤ ·)`, erasing a present element `a ∈ l` removes the entry at index
`k = l.countP (· < a)` (the first occurrence of `a`), splitting `l` into
`l.take k ++ l.drop (k + 1)`. -/
theorem Pairwise.erase_eq_take_append_drop {α : Type*} [LinearOrder α] {l : List α}
    (hl : l.Pairwise (· ≤ ·)) {a : α} (ha : a ∈ l) :
    l.erase a = l.take (l.countP (· < a)) ++ l.drop (l.countP (· < a) + 1) := by
  induction l with
  | nil => cases ha
  | cons x l ih =>
    obtain ⟨hx, hl'⟩ := pairwise_cons.mp hl
    by_cases hxa : x = a
    · subst hxa
      simp [countP_lt_eq_zero hx]
    · have ha' : a ∈ l := (mem_cons.mp ha).resolve_left (Ne.symm hxa)
      simp [hxa, lt_of_le_of_ne (hx a ha') hxa, ih hl' ha']

/-- In a list sorted by `(· ≤ ·)`, the `i`-th entry is strictly below `a` if and only if `i` lies
below the rank `l.countP (· < a)` of `a`. -/
theorem Pairwise.getElem_lt_iff_lt_countP {α : Type*} [LinearOrder α] {l : List α}
    (hl : l.Pairwise (· ≤ ·)) {i : ℕ} (hi : i < l.length) {a : α} :
    l[i] < a ↔ i < l.countP (· < a) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x l ih =>
    obtain ⟨hx, hl'⟩ := pairwise_cons.mp hl
    by_cases hxa : x < a
    · cases i with
      | zero => simp [hxa]
      | succ i => simp [hxa, ih hl' (Nat.lt_of_succ_lt_succ hi)]
    · have hax : a ≤ x := not_lt.mp hxa
      have hall : ∀ y ∈ x :: l, a ≤ y :=
        forall_mem_cons.mpr ⟨hax, fun y hy => hax.trans (hx y hy)⟩
      simp [hxa, countP_lt_eq_zero fun y hy => hax.trans (hx y hy),
        not_lt.mpr (hall _ (getElem_mem hi))]

end List
