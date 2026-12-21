/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.List.FindLastMatchIdx

/-!
# Last matching index before a cutoff

A query considers only positions strictly before the cutoff. It returns no index on a miss.
A lower-bound characterization lets a caller combine answers for concatenated lists and
searches for multiple keys.

## Main results

* `listPrevIdx?_eq_some_iff` characterizes a hit by maximality.
* `listPrevIdx?_append` reduces a concatenation to its two blocks.
* `listPrevIdx?_any_mem` combines searches for individual keys.
* `listPrevIdx?_flatMap_range` searches selected blocks and translates their indices.
-/

@[expose] public section

namespace Cslib

variable {α : Type*}

/-- The last index strictly before `k` satisfying `P`, or `none` if there is no such index. -/
def listPrevIdx? (l : List α) (P : α → Bool) (k : ℕ) : Option ℕ :=
  Cslib.ForMathlib.List.findLastMatchIdx? P (l.take k)

/-- A miss means that the predicate is false on the inspected prefix. -/
theorem listPrevIdx?_eq_none_iff {l : List α} {P : α → Bool} {k : ℕ} :
    listPrevIdx? l P k = none ↔ ∀ x ∈ l.take k, P x = false :=
  Cslib.ForMathlib.List.findLastMatchIdx?_eq_none_iff

/-- A hit is a match before the cutoff with no later match before that cutoff. -/
theorem listPrevIdx?_eq_some_iff {l : List α} {P : α → Bool} {k j : ℕ} :
    listPrevIdx? l P k = some j ↔
      j < k ∧ (∃ w, l[j]? = some w ∧ P w = true) ∧
        ∀ i, j < i → i < k → ∀ w, l[i]? = some w → P w = false := by
  rw [listPrevIdx?, Cslib.ForMathlib.List.findLastMatchIdx?_eq_some_iff]
  constructor
  · rintro ⟨hj, hP, hlast⟩
    have hjk : j < k := hj.trans_le (List.length_take_le _ _)
    refine ⟨hjk, ⟨_, (List.getElem?_take_of_lt hjk).symm.trans
      (List.getElem?_eq_getElem hj), hP⟩, fun i hji hi w hw => ?_⟩
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp
      ((List.getElem?_take_of_lt hi).trans hw)
    exact hlast i hlt hji
  · rintro ⟨hj, ⟨w, hw, hP⟩, hlast⟩
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp
      ((List.getElem?_take_of_lt hj).trans hw)
    refine ⟨hlt, hP, fun i hi hji => ?_⟩
    have hik : i < k := hi.trans_le (List.length_take_le _ _)
    exact hlast i hji hik _ ((List.getElem?_take_of_lt hik).symm.trans
      (List.getElem?_eq_getElem hi))

/-- The last hit reaches a lower bound precisely when some match does. -/
theorem exists_mem_listPrevIdx?_iff {l : List α} {P : α → Bool} {k a : ℕ} :
    (∃ i ∈ listPrevIdx? l P k, a ≤ i) ↔
      ∃ j, a ≤ j ∧ j < k ∧ ∃ w, l[j]? = some w ∧ P w = true := by
  constructor
  · rintro ⟨i, hi, hai⟩
    obtain ⟨hlt, hit, _⟩ := listPrevIdx?_eq_some_iff.mp hi
    exact ⟨i, hai, hlt, hit⟩
  · rintro ⟨j, haj, hj, w, hw, hP⟩
    cases he : listPrevIdx? l P k with
    | none =>
      have hm := List.mem_of_getElem? ((List.getElem?_take_of_lt hj).trans hw)
      exact absurd (listPrevIdx?_eq_none_iff.mp he w hm) (by simp [hP])
    | some i =>
      refine ⟨i, rfl, haj.trans (le_of_not_gt fun h => ?_)⟩
      exact absurd ((listPrevIdx?_eq_some_iff.mp he).2.2 j h hj w hw) (by simp [hP])

/-- A hit in an append comes from either side. Right-hand indices are local,
so both the lower bound and the cutoff move by the length of the left list. -/
theorem exists_mem_listPrevIdx?_append_iff {l r : List α} {P : α → Bool} {k a : ℕ} :
    (∃ i ∈ listPrevIdx? (l ++ r) P k, a ≤ i) ↔
      (∃ i ∈ listPrevIdx? l P k, a ≤ i) ∨
      ∃ i ∈ listPrevIdx? r P (k - l.length), a - l.length ≤ i := by
  simp only [exists_mem_listPrevIdx?_iff]
  constructor
  · rintro ⟨i, hai, hi, w, hw, hP⟩
    by_cases h : i < l.length
    · rw [List.getElem?_append_left h] at hw
      exact Or.inl ⟨i, hai, hi, w, hw, hP⟩
    · rw [List.getElem?_append_right (by omega)] at hw
      exact Or.inr ⟨i - l.length, by omega, by omega, w, hw, hP⟩
  · rintro (⟨i, hai, hi, w, hw, hP⟩ | ⟨i, hai, hi, w, hw, hP⟩)
    · obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hw
      exact ⟨i, hai, hi, w, (List.getElem?_append_left hlt).trans hw, hP⟩
    · refine ⟨l.length + i, by omega, by omega, w, ?_, hP⟩
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, hw]

private theorem eq_of_exists_mem_ge_iff {β : Type*} [PartialOrder β] {x y : Option β}
    (h : ∀ a, (∃ i ∈ x, a ≤ i) ↔ ∃ i ∈ y, a ≤ i) : x = y := by
  cases x <;> cases y
  · rfl
  · rename_i j
    simpa using h j
  · rename_i i
    simpa using h i
  · rename_i i j
    apply congrArg some
    exact le_antisymm (by simpa using (h i).mp ⟨i, rfl, le_rfl⟩)
      (by simpa using (h j).mpr ⟨j, rfl, le_rfl⟩)

/-- A hit in the right block takes precedence and is shifted by the left block's length. -/
theorem listPrevIdx?_append (l₁ l₂ : List α) (P : α → Bool) (k : ℕ) :
    listPrevIdx? (l₁ ++ l₂) P k =
      if k ≤ l₁.length then listPrevIdx? l₁ P k
      else match listPrevIdx? l₂ P (k - l₁.length) with
        | some j => some (l₁.length + j)
        | none => listPrevIdx? l₁ P l₁.length := by
  apply eq_of_exists_mem_ge_iff
  intro a
  rw [exists_mem_listPrevIdx?_append_iff]
  by_cases hk : k ≤ l₁.length
  · simp [hk, Nat.sub_eq_zero_of_le hk, listPrevIdx?]
  · have hl : listPrevIdx? l₁ P k = listPrevIdx? l₁ P l₁.length := by
      simp [listPrevIdx?, List.take_of_length_le (le_of_not_ge hk)]
    rw [ite_eq_right hk, hl]
    cases he : listPrevIdx? l₂ P (k - l₁.length) with
    | none => simp
    | some j =>
      have h : (∃ i ∈ listPrevIdx? l₁ P l₁.length, a ≤ i) → a ≤ l₁.length + j := by
        rw [exists_mem_listPrevIdx?_iff]
        rintro ⟨i, hai, hi, _⟩
        omega
      simp only [Option.mem_def, Option.some.injEq, exists_eq_left', Nat.sub_le_iff_le_add']
      exact or_iff_right_of_imp h

private theorem exists_mem_max_iff {x y : Option ℕ} {a : ℕ} :
    (∃ i ∈ max x y, a ≤ i) ↔ (∃ i ∈ x, a ≤ i) ∨ ∃ i ∈ y, a ≤ i := by
  cases x <;> cases y <;> simp [le_max_iff]

/-- Search for a member of a list of keys by taking the maximum of the individual answers. -/
theorem listPrevIdx?_any_mem [DecidableEq α] (l : List α) (os : List α) (k : ℕ) :
    listPrevIdx? l (fun x => decide (x ∈ os)) k =
      (os.map fun o => listPrevIdx? l (fun x => decide (x = o)) k).foldr max none := by
  induction os with
  | nil => simp [listPrevIdx?_eq_none_iff]
  | cons o os ih =>
    simp only [List.map_cons, List.foldr_cons, ← ih]
    apply eq_of_exists_mem_ge_iff
    intro a
    simp only [exists_mem_max_iff, exists_mem_listPrevIdx?_iff, decide_eq_true_eq,
      List.mem_cons, and_or_left, exists_or]

private theorem exists_mem_flatMap_range_iff {B : ℕ → List α} {P : α → Bool} {k a b : ℕ} :
    (∃ i ∈ listPrevIdx? ((List.range k).flatMap B) P b, a ≤ i) ↔
      ∃ t < k,
        let off := ((List.range t).flatMap B).length
        ∃ i ∈ listPrevIdx? (B t) P (b - off), a - off ≤ i := by
  induction k with
  | zero => simp [listPrevIdx?]
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
      exists_mem_listPrevIdx?_append_iff, ih]
    simp only [Nat.lt_succ_iff_lt_or_eq, or_and_right, exists_or, exists_eq_left]

private theorem exists_mem_foldr_max_map_iff {ts : List ℕ} {f : ℕ → Option ℕ} {a : ℕ} :
    (∃ i ∈ (ts.map f).foldr max none, a ≤ i) ↔ ∃ t ∈ ts, ∃ i ∈ f t, a ≤ i := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.foldr_cons, exists_mem_max_iff, ih, List.mem_cons,
      or_and_right, exists_or, exists_eq_left]

/-- To find the last match before a cutoff in a concatenation of blocks, search any list
of candidate blocks covering all possible matches. Translate each local answer by the total
length of the preceding blocks. The candidates may repeat or lie outside the block range. -/
theorem listPrevIdx?_flatMap_range (B : ℕ → List α) (k : ℕ) (P : α → Bool) (bound : ℕ)
    (ts : List ℕ) (hcover : ∀ s < k, s ∉ ts → ∀ x ∈ B s, P x = false) :
    listPrevIdx? ((List.range k).flatMap B) P bound =
      ((ts.filter (· < k)).map fun t =>
        let off := ((List.range t).flatMap B).length
        (listPrevIdx? (B t) P (bound - off)).map (off + ·)).foldr max none := by
  refine eq_of_exists_mem_ge_iff fun a => ?_
  rw [exists_mem_flatMap_range_iff, exists_mem_foldr_max_map_iff]
  refine exists_congr fun t => ?_
  rw [List.mem_filter, decide_eq_true_eq]
  by_cases ht : t < k
  · have shift (r : Option ℕ) (off : ℕ) :
        (∃ i ∈ r.map (off + ·), a ≤ i) ↔ ∃ i ∈ r, a - off ≤ i := by
      cases r <;> simp [Nat.add_comm]
    dsimp only
    rw [shift]
    by_cases hm : t ∈ ts
    · simp only [ht, hm, true_and]
    · have miss (b : ℕ) : listPrevIdx? (B t) P b = none :=
        listPrevIdx?_eq_none_iff.mpr fun x hx => hcover t ht hm x (List.mem_of_mem_take hx)
      simp [hm, miss]
  · simp [ht]

/-- If all matches lie in one block, only its local search and offset are needed. -/
theorem listPrevIdx?_flatMap_range_single {B : ℕ → List α} {k t : ℕ} (ht : t < k)
    (P : α → Bool) (bound : ℕ) (hother : ∀ s < k, s ≠ t → ∀ x ∈ B s, P x = false) :
    let off := ((List.range t).flatMap B).length
    listPrevIdx? ((List.range k).flatMap B) P bound =
      (listPrevIdx? (B t) P (bound - off)).map (off + ·) := by
  rw [listPrevIdx?_flatMap_range B k P bound [t] (by simpa using hother)]
  simp [ht]

end Cslib
