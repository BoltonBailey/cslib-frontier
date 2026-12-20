/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate (Mathlib Data/List)

public import CslibFrontier.Init

/-!
# Selecting a unique keyed block in a flat map

Scanning a list for a unique key and returning that entry's block reads exactly the selected
entry. Values and blocks may repeat; only keys must be distinct. Also provides
`Cslib.ForMathlib.List.filter_flatMap_tagged` for recovering a keyed payload block after filtering a
tagged flat map and `List.zipIdx_filter_snd_beq` for selecting a single index from `List.zipIdx`.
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

private theorem zipIdx_filter_snd_beq_from {α : Type*} (L : List α) (k i : ℕ) :
    (L.zipIdx k).filter (fun p => p.2 == i) =
      if h : k ≤ i ∧ i - k < L.length then [(L[i - k]'h.2, i)] else [] := by
  induction L generalizing k with
  | nil => simp
  | cons a t ih =>
    simp only [List.zipIdx_cons, List.filter_cons, ih (k + 1)]
    by_cases hki : k = i
    · subst hki
      simp
    · have hbeq : (k == i) = false := beq_false_of_ne hki
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      by_cases h : k + 1 ≤ i ∧ i - (k + 1) < t.length
      · have h' : k ≤ i ∧ i - k < (a :: t).length := ⟨by omega, by simp; omega⟩
        rw [dite_eq_left h, dite_eq_left h']
        have hsub : i - k = (i - (k + 1)) + 1 := by omega
        simp [hsub]
      · have h' : ¬ (k ≤ i ∧ i - k < (a :: t).length) := by simp; omega
        rw [dite_eq_right h, dite_eq_right h']

/-- Filtering `L.zipIdx` for position `i` returns `[(L[i], i)]` when `i < L.length` and `[]`
otherwise. -/
theorem zipIdx_filter_snd_beq {α : Type*} (L : List α) (i : ℕ) :
    L.zipIdx.filter (fun p => p.2 == i) = if h : i < L.length then [(L[i]'h, i)] else [] := by
  simpa only [Nat.zero_le, Nat.sub_zero, true_and] using zipIdx_filter_snd_beq_from L 0 i

end List

namespace Cslib.ForMathlib.List

/-- Filtering a duplicate-free tagged `flatMap` by a unique key recovers its payload list. -/
theorem filter_flatMap_tagged {α β : Type*} [DecidableEq α] (key : α)
    (l : List α) (f : α → List β) (hnd : l.Nodup) (hmem : key ∈ l) :
    ((l.flatMap fun p => (f p).map fun z => (p, z)).filter fun e => decide (e.1 = key)).map
      Prod.snd = f key := by
  rw [List.filter_flatMap, List.flatMap_eq_if_mem_of_eq_nil hnd _ key fun b _ hne =>
    List.filter_eq_nil_iff.mpr fun e he => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
      simp [hne]]
  simp [hmem, List.filter_map, Function.comp_def]

end Cslib.ForMathlib.List
