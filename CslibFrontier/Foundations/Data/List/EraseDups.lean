/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Card
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import Mathlib.Data.List.Find

/-!
# Erasing duplicates, keeping first occurrences

Core `List.eraseDups` keeps the first occurrence of each entry, in order, and core proves that it
keeps every entry (`List.mem_eraseDups`). This file adds that the result is a duplicate-free
sublist, that it fixes exactly the duplicate-free lists, and that its length is the number of
distinct entries.

## Main results

* `List.eraseDups_sublist`, `List.nodup_eraseDups`, `List.eraseDups_eq_self`.
* `List.find?_eraseDups`: the first entry satisfying a predicate is that of the list.
* `List.eraseDups_eq_map_fst_filter_zipIdx`: keeping the positions returned by `idxOf`.
* `List.toFinset_eraseDups`, `List.length_eraseDups`.
-/

public section

namespace List

variable {α : Type*}

/-- `eraseDups` keeps a sublist. -/
theorem eraseDups_sublist [BEq α] (l : List α) : l.eraseDups.Sublist l :=
  eraseDupsBy_sublist l

/-- `eraseDups` leaves no duplicates. -/
theorem nodup_eraseDups [BEq α] [LawfulBEq α] (l : List α) : l.eraseDups.Nodup :=
  (pairwise_eraseDupsBy l).imp fun h hab => by subst hab; simp at h

/-- `eraseDups` fixes exactly the duplicate-free lists. -/
theorem eraseDups_eq_self [BEq α] [LawfulBEq α] {l : List α} : l.eraseDups = l ↔ l.Nodup := by
  refine ⟨fun h => h ▸ nodup_eraseDups l, fun h => ?_⟩
  have hp := (List.perm_ext_iff_of_nodup (nodup_eraseDups l) h).mpr fun _ => List.mem_eraseDups
  exact (eraseDups_sublist l).eq_of_length hp.length_eq

/-- `eraseDups` keeps first occurrences, so its first entry satisfying `p` is that of the list. -/
theorem find?_eraseDups [BEq α] [LawfulBEq α] (p : α → Bool) (l : List α) :
    l.eraseDups.find? p = l.find? p := by
  induction l using (measure List.length).wf.induction
  rename_i l ih
  cases l with
  | nil => rfl
  | cons a l =>
    rw [eraseDups_cons, find?_cons, find?_cons]
    cases hp : p a with
    | true => rfl
    | false =>
      rw [ih _ (Nat.lt_succ_of_le (length_filter_le _ _)), find?_filter]
      refine find?_congr rfl fun x _ => ?_
      by_cases hx : x = a
      · subst hx; simp [hp]
      · simp [hx]

/-- Filtering the indexed entries to their first positions computes `eraseDups`. -/
theorem eraseDups_eq_map_fst_filter_zipIdx [BEq α] [LawfulBEq α] (l : List α) :
    l.eraseDups = (l.zipIdx.filter fun p => l.idxOf p.1 == p.2).map Prod.fst := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    rw [eraseDups_append, ih, zipIdx_append, Nat.zero_add, filter_append, map_append]
    have hprefix : (l.zipIdx.filter fun p => (l ++ [a]).idxOf p.1 == p.2) =
        l.zipIdx.filter fun p => l.idxOf p.1 == p.2 :=
      filter_congr fun p hp => by rw [idxOf_append_of_mem (fst_mem_of_mem_zipIdx hp)]
    rw [hprefix, zipIdx_singleton]
    by_cases ha : a ∈ l
    · simp [removeAll, ha, idxOf_append_of_mem ha, (idxOf_lt_length_of_mem ha).ne]
    · simp [removeAll, eraseDups_cons, ha, idxOf_append_of_notMem ha]

variable [DecidableEq α]

@[simp] theorem toFinset_eraseDups (l : List α) : l.eraseDups.toFinset = l.toFinset := by
  ext
  simp

/-- The length of `eraseDups` is the number of distinct entries. -/
theorem length_eraseDups (l : List α) : l.eraseDups.length = l.toFinset.card := by
  rw [← toFinset_eraseDups, toFinset_card_of_nodup (nodup_eraseDups l)]

end List
