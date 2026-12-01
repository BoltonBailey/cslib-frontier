/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate (Mathlib Data/List)

public import CslibFrontier.Init
import Mathlib.Data.List.Nodup

/-!
# Selecting a unique keyed block in a flat map

Scanning a list for a unique key and returning that entry's block reads exactly the selected
entry. Values and blocks may repeat; only keys must be distinct.
-/

public section

namespace List

/-- If only the entry at `a` can contribute in a duplicate-free list, the flat map returns its
block when present and the empty list otherwise. -/
theorem flatMap_eq_if_mem_of_eq_nil {α β : Type*} [DecidableEq α] {l : List α} (hl : l.Nodup)
    (f : α → List β) (a : α) (hf : ∀ b ∈ l, b ≠ a → f b = []) :
    l.flatMap f = if a ∈ l then f a else [] := by
  by_cases ha : a ∈ l
  · rw [ite_eq_left ha]
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem ha
    have hnot := (List.nodup_cons.mp (List.nodup_middle.mp hl)).1
    have hpre : pre.flatMap f = [] := List.flatMap_eq_nil_iff.mpr fun b hb =>
      hf b (List.mem_append_left _ hb) fun he => hnot (List.mem_append_left post (he ▸ hb))
    have hpost : post.flatMap f = [] := List.flatMap_eq_nil_iff.mpr fun b hb =>
      hf b (List.mem_append_right _ (List.mem_cons_of_mem _ hb)) fun he =>
        hnot (List.mem_append_right pre (he ▸ hb))
    rw [List.flatMap_append, List.flatMap_cons, hpre, hpost, List.nil_append, List.append_nil]
  · rw [ite_eq_right ha]
    exact List.flatMap_eq_nil_iff.mpr fun b hb => hf b hb fun he => ha (he ▸ hb)

/-- A keyed block scan reads the selected entry exactly when the list has distinct keys. -/
theorem flatMap_ite_key_eq {α β ι : Type*} [DecidableEq ι]
    (l : List α) (key : α → ι) (f : α → List β) (hn : (l.map key).Nodup)
    {a : α} (ha : a ∈ l) :
    (l.flatMap fun b => if key b = key a then f b else []) = f a := by
  classical
  rw [flatMap_eq_if_mem_of_eq_nil (List.Nodup.of_map key hn) _ a]
  · simp [ha]
  · exact fun b hb hne => ite_eq_right fun he => hne (List.inj_on_of_nodup_map hn hb ha he)

end List
