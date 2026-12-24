/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, additions to `Mathlib/Data/Finset/Card` and
-- `Mathlib/Algebra/BigOperators/Group/Finset/Basic`)

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Lengths, membership, and sums relating lists and finite sets

Membership-based bridges between `List.length` / `List.sum` and `Finset.card` / `Finset.sum`
without requiring a `DecidableEq` instance or exposing intermediate `List.toFinset` goals.

## Main results

* `List.Nodup.length_le_card_of_subset`: a duplicate-free list whose entries lie in `s` has
  length at most `s.card`.
* `List.Nodup.length_eq_card_of_mem_iff`: a duplicate-free list with the same elements as `s` has
  length `s.card`.
* `List.Nodup.length_eq_card_of_forall_mem`: a duplicate-free list containing every element of a
  finite type `α` has length `Fintype.card α`.
* `List.Nodup.mem_of_subset_of_card_le_length`: pigeonhole for duplicate-free lists — if every
  entry lies in `s` and `s.card ≤ l.length`, then every element of `s` lies in `l`.
* `List.Nodup.sum_map_eq_sum_of_mem_iff`: the sum of `f` along a duplicate-free list equals the
  sum of `f` over any finite set with the same elements.
* `Finset.card_le_length_of_subset`: a finite set whose elements all appear in `l` has
  cardinality at most `l.length` (no `Nodup` hypothesis needed).
* `Cslib.ForMathlib.Finset.disjoint_foldr_union`: a finite set disjoint from every member of `l` is
  disjoint from their folded union `l.foldr (· ∪ ·) ∅`.
* `Cslib.ForMathlib.Finset.card_foldr_union_of_pairwise`: the cardinality of a folded union of
  pairwise-disjoint finite sets equals the sum of their cardinalities.
* `Cslib.ForMathlib.Finset.foldr_union_subset`: a folded union of subsets of `U` stays contained in
  `U`.
* `Cslib.ForMathlib.Finset.mem_foldr_union_of_mem`: any element of a member set `s ∈ l` belongs to
  `l.foldr (· ∪ ·) ∅`.
* `Cslib.ForMathlib.Finset.perm_foldr_union_toList`: flattening `Finset.toList` across a
  pairwise-disjoint list of finite sets permutes `(l.foldr (· ∪ ·) ∅).toList`.
* `Cslib.ForMathlib.Finset.foldr_stream_eq_of_insert`,
  `Cslib.ForMathlib.Finset.foldr_stream_univ`: evaluating `List.foldr` over a duplicate-free list
  or `Finset.univ.toList` against a `Finset`-indexed state invariant that tracks `insert`.
-/

public section

namespace List

open Classical in
/-- A duplicate-free list whose entries all lie in a finite set `s` has length at most `s.card`. -/
theorem Nodup.length_le_card_of_subset {α : Type*} {l : List α} {s : Finset α}
    (hl : l.Nodup) (h : ∀ x ∈ l, x ∈ s) : l.length ≤ s.card :=
  (List.toFinset_card_of_nodup hl).symm.trans_le <|
    Finset.card_le_card fun x hx => h x (List.mem_toFinset.mp hx)

open Classical in
/-- A duplicate-free list with the same elements as a finite set `s` has length `s.card`. -/
theorem Nodup.length_eq_card_of_mem_iff {α : Type*} {l : List α} {s : Finset α}
    (hl : l.Nodup) (h : ∀ x, x ∈ l ↔ x ∈ s) : l.length = s.card :=
  (List.toFinset_card_of_nodup hl).symm.trans <|
    congrArg Finset.card (Finset.ext fun x => List.mem_toFinset.trans (h x))

/-- A duplicate-free list containing every element of a finite type `α` has length
`Fintype.card α`. -/
theorem Nodup.length_eq_card_of_forall_mem {α : Type*} [Fintype α] {l : List α}
    (hl : l.Nodup) (h : ∀ x, x ∈ l) : l.length = Fintype.card α :=
  (hl.length_eq_card_of_mem_iff (s := Finset.univ) fun x =>
    ⟨fun _ => Finset.mem_univ x, fun _ => h x⟩).trans Finset.card_univ

open Classical in
/-- A duplicate-free list of length at least `s.card` whose entries all lie in `s` contains every
element of `s`. -/
theorem Nodup.mem_of_subset_of_card_le_length {α : Type*} {l : List α} {s : Finset α}
    (hl : l.Nodup) (hsub : ∀ x ∈ l, x ∈ s) (hcard : s.card ≤ l.length) {x : α} (hx : x ∈ s) :
    x ∈ l :=
  List.mem_toFinset.mp <| (Finset.eq_of_subset_of_card_le
    (fun y hy => hsub y (List.mem_toFinset.mp hy))
    (hcard.trans_eq (List.toFinset_card_of_nodup hl).symm)).symm ▸ hx

open Classical in
/-- The sum of `f` along a duplicate-free list equals the sum of `f` over any finite set with the
same elements. -/
theorem Nodup.sum_map_eq_sum_of_mem_iff {α β : Type*} [AddCommMonoid β]
    {l : List α} {s : Finset α} (hl : l.Nodup) {f : α → β}
    (h : ∀ x, x ∈ l ↔ x ∈ s) : (l.map f).sum = ∑ x ∈ s, f x :=
  (List.sum_toFinset f hl).symm.trans <|
    congrArg (Finset.sum · f) (Finset.ext fun x => List.mem_toFinset.trans (h x))

end List

namespace Finset

open Classical in
/-- A finite set whose elements all appear in a list `l` has cardinality at most `l.length`. -/
theorem card_le_length_of_subset {α : Type*} {s : Finset α} {l : List α}
    (h : ∀ x ∈ s, x ∈ l) : s.card ≤ l.length :=
  (Finset.card_le_card fun x hx => List.mem_toFinset.mpr (h x hx)).trans l.toFinset_card_le

end Finset

namespace Cslib.ForMathlib.Finset

/-- A finite set disjoint from every member of `l` is disjoint from their folded union. -/
theorem disjoint_foldr_union {α : Type*} [DecidableEq α] {s : Finset α} :
    ∀ {l : List (Finset α)}, (∀ t ∈ l, Disjoint s t) → Disjoint s (l.foldr (· ∪ ·) ∅)
  | [], _ => Finset.disjoint_empty_right _
  | x :: _, h =>
      Finset.disjoint_union_right.mpr ⟨h x List.mem_cons_self,
        disjoint_foldr_union fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

/-- Cardinality of a folded union of pairwise-disjoint finite sets equals the sum of their
cardinalities. -/
theorem card_foldr_union_of_pairwise {α : Type*} [DecidableEq α] :
    ∀ {l : List (Finset α)}, l.Pairwise Disjoint →
      (l.foldr (· ∪ ·) (∅ : Finset α)).card = (l.map Finset.card).sum
  | [], _ => by simp
  | x :: xs, hpw => by
      obtain ⟨hrel, htl⟩ := List.pairwise_cons.mp hpw
      simp only [List.foldr_cons, List.map_cons, List.sum_cons,
        Finset.card_union_of_disjoint (disjoint_foldr_union hrel),
        card_foldr_union_of_pairwise htl]

/-- A folded union of subsets of `U` stays contained in `U`. -/
theorem foldr_union_subset {α : Type*} [DecidableEq α] {U : Finset α} :
    ∀ {l : List (Finset α)}, (∀ s ∈ l, s ⊆ U) → l.foldr (· ∪ ·) ∅ ⊆ U
  | [], _ => Finset.empty_subset _
  | x :: _, h =>
      Finset.union_subset (h x List.mem_cons_self)
        (foldr_union_subset fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- Any element of a member set `s ∈ l` belongs to the folded union `l.foldr (· ∪ ·) ∅`. -/
theorem mem_foldr_union_of_mem {α : Type*} [DecidableEq α] {s : Finset α} {a : α}
    (ha : a ∈ s) : ∀ {l : List (Finset α)}, s ∈ l → a ∈ l.foldr (· ∪ ·) ∅
  | [], h => by cases h
  | _ :: _, h => by
      rcases List.mem_cons.mp h with rfl | ht
      · exact Finset.mem_union_left _ ha
      · exact Finset.mem_union_right _ (mem_foldr_union_of_mem ha ht)

/-- Flattening `Finset.toList` across a pairwise-disjoint list of finite sets is a permutation of
`(l.foldr (· ∪ ·) ∅).toList`. -/
theorem perm_foldr_union_toList {α : Type*} [DecidableEq α] {l : List (Finset α)}
    (hdisj : l.Pairwise Disjoint) :
    (l.flatMap Finset.toList).Perm (l.foldr (· ∪ ·) (∅ : Finset α)).toList := by
  induction l with
  | nil => simp
  | cons s l ih =>
    rw [List.pairwise_cons] at hdisj
    rw [List.flatMap_cons, List.foldr_cons]
    refine ((ih hdisj.2).append_left _).trans ?_
    have hd := disjoint_foldr_union hdisj.1
    rw [List.perm_ext_iff_of_nodup
      (List.nodup_append.mpr ⟨Finset.nodup_toList _, Finset.nodup_toList _,
        fun _ hx1 _ hx2 heq => Finset.disjoint_left.mp hd (Finset.mem_toList.mp hx1)
          (heq ▸ Finset.mem_toList.mp hx2)⟩)
      (Finset.nodup_toList _)]
    simp

/-- Folding a per-element update `step : α → σ → σ` over any duplicate-free list `as : List α`
starting from `init` reaches `upTo as.toFinset`, provided `upTo ∅ = init` and
`step a (upTo s) = upTo (insert a s)` whenever `a ∉ s`. -/
theorem foldr_stream_eq_of_insert {α σ : Type*} [DecidableEq α]
    (step : α → σ → σ) (upTo : Finset α → σ) {init : σ}
    (hempty : upTo ∅ = init)
    (hstep : ∀ {a : α} {s : Finset α}, a ∉ s → step a (upTo s) = upTo (insert a s))
    {as : List α} (hnd : as.Nodup) :
    as.foldr step init = upTo as.toFinset := by
  induction as with
  | nil =>
    simp only [List.foldr_nil, List.toFinset_nil, hempty]
  | cons a as ih =>
    obtain ⟨ha, hnd⟩ := List.nodup_cons.mp hnd
    simp only [List.foldr_cons, ih hnd, List.toFinset_cons,
      hstep (List.mem_toFinset.not.mpr ha)]

/-- Folding `step : α → σ → σ` once over `(Finset.univ : Finset α).toList` starting from `init`
produces `upTo Finset.univ`, provided `upTo ∅ = init` and `step a (upTo s) = upTo (insert a s)`
whenever `a ∉ s`. -/
theorem foldr_stream_univ {α σ : Type*} [Fintype α] [DecidableEq α]
    (step : α → σ → σ) (upTo : Finset α → σ) {init : σ}
    (hempty : upTo ∅ = init)
    (hstep : ∀ {a : α} {s : Finset α}, a ∉ s → step a (upTo s) = upTo (insert a s)) :
    (Finset.univ : Finset α).toList.foldr step init = upTo Finset.univ := by
  rw [foldr_stream_eq_of_insert step upTo hempty hstep (Finset.nodup_toList _),
    Finset.toList_toFinset]

end Cslib.ForMathlib.Finset
