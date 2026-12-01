/-
Copyright (c) 2026 Paulo Matos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paulo Matos
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Rope.Split
import CslibFrontier.Foundations.Data.List.InsertIdx

/-!
# Ropes: derived edits

Insertion, extraction, range erasure and replacement, each built from `Rope.splitAt`,
`Rope.join` and `Rope.singleton` alone:

* `insertAt t i x` splits at `i` and joins the prefix, the singleton and the suffix. It is the
  identity when `i` is past the length.
* `extract t i j` splits at `i` and keeps the first `j - i` elements of the suffix.
* `erase t i j` splits at `i`, drops the first `j - i` elements of the suffix and joins the rest
  back on. It is the identity when `j < i`.
* `set t i x` splits at `i`, drops one element of the suffix and joins the prefix, the singleton
  and the rest. It is the identity when `i` is at or past the length.

Ranges are half-open. The guards give core's conventions: the list models are `List.insertIdx`,
`List.extract`, `take i ++ drop j` and `List.set`. For a well-formed input every output is
well-formed. The length effects follow from the list models, and the height effects follow from
`Rope.height_splitAt_le` and `Rope.height_join`.

## Main definitions

* `Rope.insertAt`, `Rope.extract`, `Rope.erase`, `Rope.set`: the derived edits.

## Main results

* `Rope.toList_insertAt`, `Rope.toList_extract`, `Rope.toList_erase`, `Rope.toList_set`: the
  list models.
* `Rope.isWF_insertAt`, `Rope.isWF_extract`, `Rope.isWF_erase`, `Rope.isWF_set`:
  well-formedness of the outputs.
* `Rope.length_insertAt`, `Rope.length_extract`, `Rope.length_erase`, `Rope.length_set`: the
  length effects.
* `Rope.height_insertAt_le`, `Rope.height_extract_le`, `Rope.height_erase_le`,
  `Rope.height_set_le`: the height effects.
* `Rope.extract_of_le`: an extraction over a reversed or empty range is `empty`.

The guarded cases are the unfoldings `Rope.insertAt_of_length_lt`, `Rope.erase_of_lt` and
`Rope.set_of_length_le`.
-/

public section

universe u

namespace Cslib.DataStructure.Rope

variable {α : Type u}

/-- Insert `x` before position `i`, or at the end when `i` is the length. The identity when `i` is
past the length. -/
@[expose] def insertAt (t : Rope α) (i : ℕ) (x : α) : Rope α :=
  if t.length < i then t
  else
    let s := splitAt t i
    join (join s.1 (singleton x)) s.2

/-- The elements at positions `i` up to but not including `j`. Empty when `j ≤ i`. -/
@[expose] def extract (t : Rope α) (i j : ℕ) : Rope α :=
  (splitAt (splitAt t i).2 (j - i)).1

/-- Remove the elements at positions `i` up to but not including `j`. The identity when `j < i`. -/
@[expose] def erase (t : Rope α) (i j : ℕ) : Rope α :=
  if j < i then t
  else
    let s := splitAt t i
    join s.1 (splitAt s.2 (j - i)).2

/-- Replace the element at position `i` with `x`. The identity when `i` is at or past the
length. -/
@[expose] def set (t : Rope α) (i : ℕ) (x : α) : Rope α :=
  if t.length ≤ i then t
  else
    let s := splitAt t i
    join (join s.1 (singleton x)) (splitAt s.2 1).2

/-! ### The guarded and empty cases -/

theorem insertAt_of_length_lt {t : Rope α} {i : ℕ} (h : t.length < i) (x : α) :
    insertAt t i x = t := by
  simp [insertAt, h]

theorem erase_of_lt {t : Rope α} {i j : ℕ} (h : j < i) : erase t i j = t := by
  simp [erase, h]

theorem set_of_length_le {t : Rope α} {i : ℕ} (h : t.length ≤ i) (x : α) : set t i x = t := by
  simp [set, h]

variable {B : ℕ} {t : Rope α}

/-- An extraction with `j ≤ i` is `empty`. -/
theorem extract_of_le (hw : IsWF B t) {i j : ℕ} (h : j ≤ i) : extract t i j = .empty := by
  rw [extract, Nat.sub_eq_zero_of_le h, splitAt_zero (isWF_splitAt hw i).2]

/-! ### The list models -/

/-- Insertion represents `List.insertIdx`. It needs only correct caches, since it splits only the
input. -/
theorem toList_insertAt (hc : CacheCorrect t) (i : ℕ) (x : α) :
    (insertAt t i x).toList = t.toList.insertIdx i x := by
  have hl := length_eq_length_toList hc
  by_cases h : t.length < i
  · rw [insertAt_of_length_lt h, List.insertIdx_of_length_lt (by omega)]
  · obtain ⟨h₁, h₂⟩ := toList_splitAt hc i
    simp [insertAt, h, h₁, h₂,
      List.insertIdx_eq_take_append_cons_drop x (by omega : i ≤ t.toList.length)]

theorem toList_extract (hw : IsWF B t) (i j : ℕ) :
    (extract t i j).toList = t.toList.extract i j := by
  rw [extract, (toList_splitAt (isWF_splitAt hw i).2.cacheCorrect _).1,
    (toList_splitAt hw.cacheCorrect i).2, List.extract_eq_take_drop]

/-- Erasure represents `take i ++ drop j` when `i ≤ j`, and is the identity otherwise. -/
theorem toList_erase (hw : IsWF B t) (i j : ℕ) :
    (erase t i j).toList = if j < i then t.toList else t.toList.take i ++ t.toList.drop j := by
  by_cases h : j < i
  · simp [erase_of_lt h, h]
  · simp [erase, h, (toList_splitAt hw.cacheCorrect i).1,
      (toList_splitAt (isWF_splitAt hw i).2.cacheCorrect _).2, (toList_splitAt hw.cacheCorrect i).2,
      List.drop_drop, show i + (j - i) = j by omega]

theorem toList_set (hw : IsWF B t) (i : ℕ) (x : α) :
    (set t i x).toList = t.toList.set i x := by
  have hl := length_eq_length_toList hw.cacheCorrect
  by_cases h : t.length ≤ i
  · rw [set_of_length_le h, List.set_eq_of_length_le (by omega)]
  · simp only [List.set_eq_take_append_cons_drop, show i < t.toList.length by omega, ↓reduceIte]
    simp [set, h, (toList_splitAt hw.cacheCorrect i).1,
      (toList_splitAt (isWF_splitAt hw i).2.cacheCorrect 1).2, (toList_splitAt hw.cacheCorrect i).2,
      List.drop_drop]

/-! ### Well-formedness -/

theorem isWF_insertAt (hB : 1 ≤ B) (hw : IsWF B t) (i : ℕ) (x : α) :
    IsWF B (insertAt t i x) := by
  by_cases h : t.length < i
  · rwa [insertAt_of_length_lt h]
  · obtain ⟨w₁, w₂⟩ := isWF_splitAt hw i
    simpa [insertAt, h] using isWF_join (isWF_join w₁ (isWF_singleton hB x)) w₂

theorem isWF_extract (hw : IsWF B t) (i j : ℕ) : IsWF B (extract t i j) :=
  (isWF_splitAt (isWF_splitAt hw i).2 (j - i)).1

theorem isWF_erase (hw : IsWF B t) (i j : ℕ) : IsWF B (erase t i j) := by
  by_cases h : j < i
  · rwa [erase_of_lt h]
  · obtain ⟨w₁, w₂⟩ := isWF_splitAt hw i
    simpa [erase, h] using isWF_join w₁ (isWF_splitAt w₂ (j - i)).2

theorem isWF_set (hB : 1 ≤ B) (hw : IsWF B t) (i : ℕ) (x : α) : IsWF B (set t i x) := by
  by_cases h : t.length ≤ i
  · rwa [set_of_length_le h]
  · obtain ⟨w₁, w₂⟩ := isWF_splitAt hw i
    simpa [set, h] using
      isWF_join (isWF_join w₁ (isWF_singleton hB x)) (isWF_splitAt w₂ 1).2

/-! ### Lengths -/

/-- Insertion adds one element exactly when `i ≤ t.length`. -/
theorem length_insertAt (hB : 1 ≤ B) (hw : IsWF B t) (i : ℕ) (x : α) :
    (insertAt t i x).length = if i ≤ t.length then t.length + 1 else t.length := by
  rw [length_eq_length_toList (isWF_insertAt hB hw i x).cacheCorrect,
    toList_insertAt hw.cacheCorrect, List.length_insertIdx,
    ← length_eq_length_toList hw.cacheCorrect]

theorem length_extract (hw : IsWF B t) (i j : ℕ) :
    (extract t i j).length = min (j - i) (t.length - i) := by
  rw [length_eq_length_toList (isWF_extract hw i j).cacheCorrect, toList_extract hw,
    List.extract_eq_take_drop, List.length_take, List.length_drop,
    ← length_eq_length_toList hw.cacheCorrect]

theorem length_erase (hw : IsWF B t) {i j : ℕ} (h : i ≤ j) :
    (erase t i j).length = min i t.length + (t.length - j) := by
  rw [length_eq_length_toList (isWF_erase hw i j).cacheCorrect, toList_erase hw]
  simp only [show ¬j < i by omega, ↓reduceIte, List.length_append, List.length_take,
    List.length_drop, ← length_eq_length_toList hw.cacheCorrect]

theorem length_set (hB : 1 ≤ B) (hw : IsWF B t) (i : ℕ) (x : α) :
    (set t i x).length = t.length := by
  rw [length_eq_length_toList (isWF_set hB hw i x).cacheCorrect, toList_set hw, List.length_set,
    ← length_eq_length_toList hw.cacheCorrect]

/-! ### Heights -/

private theorem height_join_singleton_join_le {l r : Rope α} (hB : 1 ≤ B)
    (hl : IsWF B l) (hr : IsWF B r) (x : α) :
    (join (join l (singleton x)) r).height ≤ max l.height r.height + 2 := by
  have hs := isWF_singleton hB x
  have hleft := (height_join hl hs).2
  have hright := (height_join (isWF_join hl hs) hr).2
  have hsingle : (singleton x).height = 0 := rfl
  omega

/-- Insertion raises the height by at most two: one for each join. -/
theorem height_insertAt_le (hB : 1 ≤ B) (hw : IsWF B t) (i : ℕ) (x : α) :
    (insertAt t i x).height ≤ t.height + 2 := by
  by_cases h : t.length < i
  · rw [insertAt_of_length_lt h]
    omega
  · obtain ⟨w₁, w₂⟩ := isWF_splitAt hw i
    obtain ⟨g₁, g₂⟩ := height_splitAt_le hw i
    have := height_join_singleton_join_le hB w₁ w₂ x
    simp only [insertAt, h, ↓reduceIte]
    omega

theorem height_extract_le (hw : IsWF B t) (i j : ℕ) : (extract t i j).height ≤ t.height :=
  ((height_splitAt_le (isWF_splitAt hw i).2 (j - i)).1).trans (height_splitAt_le hw i).2

/-- Erasure raises the height by at most one, for its one join. -/
theorem height_erase_le (hw : IsWF B t) (i j : ℕ) : (erase t i j).height ≤ t.height + 1 := by
  by_cases h : j < i
  · rw [erase_of_lt h]
    omega
  · obtain ⟨w₁, w₂⟩ := isWF_splitAt hw i
    obtain ⟨g₁, g₂⟩ := height_splitAt_le hw i
    have := (height_splitAt_le w₂ (j - i)).2
    have := (height_join w₁ (isWF_splitAt w₂ (j - i)).2).2
    simp only [erase, h, ↓reduceIte]
    omega

/-- Replacement raises the height by at most two: one for each join. -/
theorem height_set_le (hB : 1 ≤ B) (hw : IsWF B t) (i : ℕ) (x : α) :
    (set t i x).height ≤ t.height + 2 := by
  by_cases h : t.length ≤ i
  · rw [set_of_length_le h]
    omega
  · obtain ⟨w₁, w₂⟩ := isWF_splitAt hw i
    obtain ⟨g₁, g₂⟩ := height_splitAt_le hw i
    have := (height_splitAt_le w₂ 1).2
    have := height_join_singleton_join_le hB w₁ (isWF_splitAt w₂ 1).2 x
    simp only [set, h, ↓reduceIte]
    omega

end Cslib.DataStructure.Rope
