/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger, Jonathan Katz
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.List.Sort
import Mathlib.Data.List.Chain

/-!
# Insertion, erasure, and rank in sorted lists

In a list `l` sorted by `(· ≤ ·)` over a linear order, the rank `l.countP (· < a)` of `a` gives
the exact split position at which `List.orderedInsert (· ≤ ·) a l` inserts `a` and at which
`l.erase a` removes `a` when `a ∈ l`, and characterizes the indices `i` whose entry satisfies
`l[i] < a`.

`List.insertSorted` is `List.orderedInsert (· ≤ ·)` with an exposed body, so that the kernel can
evaluate it in importing modules (the body of `List.orderedInsert` is not exposed);
`List.insertSorted_eq_orderedInsert` transfers Mathlib's lemmas. `List.insertSortedUnique` inserts
into a strictly increasing list, skipping an equal entry.

## Main results

* `List.insertSorted_eq_orderedInsert`: the exposed insertion is `List.orderedInsert (· ≤ ·)`.
* `List.Pairwise.insertSortedUnique`: insertion without repetition preserves strict ordering.
* `List.Pairwise.orderedInsert_eq_take_append_drop`: in a sorted list, `orderedInsert (· ≤ ·) a l`
  splits `l` at `l.countP (· < a)` into `l.take k ++ a :: l.drop k`.
* `List.Pairwise.erase_eq_take_append_drop`: in a sorted list containing `a`, `l.erase a` splits
  `l` at `k = l.countP (· < a)` into `l.take k ++ l.drop (k + 1)`.
* `List.Pairwise.getElem_lt_iff_lt_countP`: in a sorted list, `l[i] < a ↔ i < l.countP (· < a)`.
* `Cslib.ForMathlib.List.isChain_insertionSort_of_total`: insertion sort produces a `List.IsChain`
  for every total decidable relation, without requiring transitivity.
* `Cslib.ForMathlib.List.exists_cut_of_isChain`: along a chain for a relation propagating `P`
  backward, `P` holds on an initial prefix and fails thereafter.
-/

public section

namespace List

/-- Insert `x` before the first entry at least `x`: `List.orderedInsert (· ≤ ·)`
(`List.insertSorted_eq_orderedInsert`), with a body exposed to importing modules, so that
`decide +kernel` can evaluate it there. -/
@[expose] def insertSorted {α : Type*} [LinearOrder α] (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSorted x ys

/-- `List.insertSorted` is `List.orderedInsert (· ≤ ·)`, so Mathlib's lemmas about it apply. -/
theorem insertSorted_eq_orderedInsert {α : Type*} [LinearOrder α] (x : α) :
    ∀ l : List α, insertSorted x l = l.orderedInsert (· ≤ ·) x
  | [] => by simp [insertSorted]
  | y :: l => by simp [insertSorted, insertSorted_eq_orderedInsert x l]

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

namespace Cslib.ForMathlib.List

/-- Insertion into a chain preserves `List.IsChain` for every total decidable relation, without
requiring transitivity. -/
private theorem isChain_orderedInsert_of_total {α : Type*} (r : α → α → Prop) [DecidableRel r]
    (htotal : ∀ x y, r x y ∨ r y x) (a : α) :
    ∀ {l : List α}, l.IsChain r → (l.orderedInsert r a).IsChain r
  | [], _ => by simp
  | [b], _ => by
    by_cases hab : r a b
    · simp [hab]
    · simp [hab, (htotal a b).resolve_left hab]
  | b :: c :: xs, hl => by
    have hbc : r b c := (List.isChain_cons_cons.mp hl).1
    have hcxs : (c :: xs).IsChain r := (List.isChain_cons_cons.mp hl).2
    by_cases hab : r a b
    · rw [List.orderedInsert_cons, ite_eq_left hab]
      exact List.isChain_cons_cons.mpr ⟨hab, hl⟩
    · have hba : r b a := (htotal a b).resolve_left hab
      rw [List.orderedInsert_cons, ite_eq_right hab]
      have htail : ((c :: xs).orderedInsert r a).IsChain r :=
        isChain_orderedInsert_of_total r htotal a hcxs
      by_cases hac : r a c
      · rw [List.orderedInsert_cons, ite_eq_left hac] at htail ⊢
        exact List.isChain_cons_cons.mpr ⟨hba, htail⟩
      · rw [List.orderedInsert_cons, ite_eq_right hac] at htail ⊢
        exact List.isChain_cons_cons.mpr ⟨hbc, htail⟩

/-- Insertion sort produces a `List.IsChain` for every total decidable relation, without
requiring transitivity. -/
theorem isChain_insertionSort_of_total {α : Type*} (r : α → α → Prop) [DecidableRel r]
    (htotal : ∀ x y, r x y ∨ r y x) (l : List α) :
    (l.insertionSort r).IsChain r := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    rw [List.insertionSort_cons]
    exact isChain_orderedInsert_of_total r htotal a ih

/-- Along a chain for a relation that propagates a predicate `P` backward, a false head forces
every tail element to be false. -/
private theorem not_of_isChain_of_not_head {α : Type*} {r : α → α → Prop} {P : α → Prop}
    (hstep : ∀ x y, r x y → P y → P x) :
    ∀ {a : α} {xs : List α}, (a :: xs).IsChain r → ¬ P a → ∀ x ∈ xs, ¬ P x
  | _, [], _, _, _, hx => nomatch hx
  | a, b :: ys, hch, hna, x, hx => by
    have hab : r a b := (List.isChain_cons_cons.mp hch).1
    have hbys : (b :: ys).IsChain r := (List.isChain_cons_cons.mp hch).2
    have hnb : ¬ P b := fun hb => hna (hstep a b hab hb)
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact hnb
    · exact not_of_isChain_of_not_head hstep hbys hnb x hmem

/-- **Cut existence along a covering chain.** If `l` is a chain for a relation `r` that propagates
`P` backward, then `P` holds on an initial prefix `0, ..., k - 1` of `l` and fails thereafter. -/
theorem exists_cut_of_isChain {α : Type*} {r : α → α → Prop} {P : α → Prop}
    (hstep : ∀ x y, r x y → P y → P x) :
    ∀ l : List α, l.IsChain r →
      ∃ k ≤ l.length, ∀ i (hi : i < l.length), P l[i] ↔ i < k
  | [], _ => ⟨0, le_rfl, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | a :: xs, hch => by
    classical
    by_cases ha : P a
    · obtain ⟨k, hk, hcut⟩ := exists_cut_of_isChain hstep xs (List.isChain_cons.mp hch).2
      refine ⟨k + 1, Nat.succ_le_succ hk, fun i hi => ?_⟩
      cases i with
      | zero => simp [ha]
      | succ j =>
        simpa using hcut j (Nat.lt_of_succ_lt_succ hi)
    · refine ⟨0, Nat.zero_le _, fun i hi => ?_⟩
      cases i with
      | zero => simp [ha]
      | succ j =>
        have hj : j < xs.length := Nat.lt_of_succ_lt_succ hi
        have hnj : ¬ P xs[j] :=
          not_of_isChain_of_not_head hstep hch ha xs[j] (List.getElem_mem hj)
        simp [hnj]

end Cslib.ForMathlib.List
