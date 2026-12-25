/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.List.FindLastMatchIdx
import CslibFrontier.Foundations.Data.Option

/-!
# Last matching index before a cutoff

A query considers only positions strictly before the cutoff. It returns no index on a miss.
A lower-bound characterization lets a caller combine answers for concatenated lists and
searches for multiple keys.

## Main results

* `listPrevIdx?_eq_some_iff` characterizes a hit by maximality.
* `listPrevIdx?_append` reduces a concatenation to its two blocks.
* `listPrevIdx?_any_mem` combines searches for individual keys, and
  `exists_mem_foldr_max_map_iff` finds the key whose answer reaches a bound on their maximum.
* `listPrevIdx?_eq_of_forall_hit_le`: two searches before the same cutoff agree if each match
  before the cutoff in one list is followed, before the cutoff, by a match in the other.
* `listPrevIdx?_eq_of_forall_ne_hit`: the same for two lists with the same predicate, when after
  every position where they differ and either has a match, both have a common match.
* `listPrevIdx?_flatMap_range` searches selected blocks and translates their indices.
* `listPrevIdx?_append_beq` and `listPrevIdx?_map_beq` search for a key in a concatenation and
  through a renaming.
* `listPrevIdx?_beq_eq_foldr_max` searches for a key whose positions are listed, and
  `listPrevIdx?_flatMap_range_map_beq` for a key read by a single block of renamed lists.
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

/-- No position lies before the cutoff `0`. -/
@[simp] theorem listPrevIdx?_zero (l : List α) (P : α → Bool) : listPrevIdx? l P 0 = none := by
  simp [listPrevIdx?]

/-- Raising the cutoff by one inspects position `k`: a match there is the new last hit. -/
theorem listPrevIdx?_succ (l : List α) (P : α → Bool) (k : ℕ) :
    listPrevIdx? l P (k + 1) = if (l[k]?).any P then some k else listPrevIdx? l P k := by
  rw [listPrevIdx?, listPrevIdx?, List.take_add_one]
  rcases h : l[k]? with _ | x
  · simp
  · rw [Option.toList_some, Cslib.ForMathlib.List.findLastMatchIdx?_append_singleton,
      List.length_take, Nat.min_eq_left (List.getElem?_eq_some_iff.mp h).1.le, Option.any_some]

/-- A miss is certified by the predicate failing on the whole list. -/
theorem listPrevIdx?_eq_none_of_forall {l : List α} {P : α → Bool} {k : ℕ}
    (h : ∀ x ∈ l, P x = false) : listPrevIdx? l P k = none :=
  listPrevIdx?_eq_none_iff.mpr fun x hx => h x (List.mem_of_mem_take hx)

/-- A cutoff past the end of the list inspects the whole list. -/
theorem listPrevIdx?_of_length_le {l : List α} {P : α → Bool} {k : ℕ} (h : l.length ≤ k) :
    listPrevIdx? l P k = listPrevIdx? l P l.length := by
  simp [listPrevIdx?, List.take_of_length_le h]

/-- The cutoff may be clipped to the length of the list. -/
theorem listPrevIdx?_min_length (l : List α) (P : α → Bool) (k : ℕ) :
    listPrevIdx? l P (min l.length k) = listPrevIdx? l P k := by
  by_cases h : l.length ≤ k
  · rw [Nat.min_eq_left h, listPrevIdx?_of_length_le h]
  · rw [Nat.min_eq_right (le_of_not_ge h)]

/-- The search only depends on the predicate on members of the list. -/
theorem listPrevIdx?_congr {l : List α} {P Q : α → Bool} {k : ℕ}
    (h : ∀ x ∈ l, P x = Q x) : listPrevIdx? l P k = listPrevIdx? l Q k := by
  refine ForMathlib.Option.eq_of_exists_mem_ge_iff fun a => ?_
  simp only [exists_mem_listPrevIdx?_iff]
  exact exists_congr fun j => and_congr_right fun _ => and_congr_right fun _ =>
    exists_congr fun w => and_congr_right fun hw => by rw [h w (List.mem_of_getElem? hw)]

/-- Two searches before the same cutoff have the same answer if each match before the cutoff in
one list is followed, before the cutoff, by a match in the other. -/
theorem listPrevIdx?_eq_of_forall_hit_le {l₁ l₂ : List α} {P₁ P₂ : α → Bool} {k : ℕ}
    (h₁₂ : ∀ j < k, (∃ x, l₁[j]? = some x ∧ P₁ x = true) →
      ∃ i, j ≤ i ∧ i < k ∧ ∃ y, l₂[i]? = some y ∧ P₂ y = true)
    (h₂₁ : ∀ j < k, (∃ y, l₂[j]? = some y ∧ P₂ y = true) →
      ∃ i, j ≤ i ∧ i < k ∧ ∃ x, l₁[i]? = some x ∧ P₁ x = true) :
    listPrevIdx? l₁ P₁ k = listPrevIdx? l₂ P₂ k := by
  refine ForMathlib.Option.eq_of_exists_mem_ge_iff fun a => ?_
  simp only [exists_mem_listPrevIdx?_iff]
  constructor
  · rintro ⟨j, haj, hj, hit⟩
    obtain ⟨i, hji, hi, hit⟩ := h₁₂ j hj hit
    exact ⟨i, haj.trans hji, hi, hit⟩
  · rintro ⟨j, haj, hj, hit⟩
    obtain ⟨i, hji, hi, hit⟩ := h₂₁ j hj hit
    exact ⟨i, haj.trans hji, hi, hit⟩

/-- Two searches with the same predicate before the same cutoff have the same answer if, at each
position before the cutoff where the lists differ and either list has a match, both lists have a
common match at some position at or after that position and before the cutoff. -/
theorem listPrevIdx?_eq_of_forall_ne_hit {l₁ l₂ : List α} {P : α → Bool} {k : ℕ}
    (h : ∀ j < k, l₁[j]? ≠ l₂[j]? → (∃ x, (l₁[j]? = some x ∨ l₂[j]? = some x) ∧ P x = true) →
      ∃ i, j ≤ i ∧ i < k ∧ ∃ y, l₁[i]? = some y ∧ l₂[i]? = some y ∧ P y = true) :
    listPrevIdx? l₁ P k = listPrevIdx? l₂ P k := by
  refine listPrevIdx?_eq_of_forall_hit_le (fun j hj ⟨x, hx, hP⟩ => ?_) fun j hj ⟨x, hx, hP⟩ => ?_
  · by_cases he : l₁[j]? = l₂[j]?
    · exact ⟨j, le_rfl, hj, x, he ▸ hx, hP⟩
    obtain ⟨i, hji, hi, y, -, hy, hPy⟩ := h j hj he ⟨x, .inl hx, hP⟩
    exact ⟨i, hji, hi, y, hy, hPy⟩
  · by_cases he : l₁[j]? = l₂[j]?
    · exact ⟨j, le_rfl, hj, x, he.symm ▸ hx, hP⟩
    obtain ⟨i, hji, hi, y, hy, -, hPy⟩ := h j hj he ⟨x, .inr hx, hP⟩
    exact ⟨i, hji, hi, y, hy, hPy⟩

/-- Searching a mapped list is searching the original list for the pulled-back predicate. -/
theorem listPrevIdx?_map {β : Type*} (f : α → β) (l : List α) (P : β → Bool) (k : ℕ) :
    listPrevIdx? (l.map f) P k = listPrevIdx? l (fun x => P (f x)) k := by
  refine ForMathlib.Option.eq_of_exists_mem_ge_iff fun a => ?_
  simp only [exists_mem_listPrevIdx?_iff, List.getElem?_map]
  refine exists_congr fun j => and_congr_right fun _ => and_congr_right fun _ => ?_
  cases l[j]? <;> simp

/-- A hit in the right block takes precedence and is shifted by the left block's length. -/
theorem listPrevIdx?_append (l₁ l₂ : List α) (P : α → Bool) (k : ℕ) :
    listPrevIdx? (l₁ ++ l₂) P k =
      if k ≤ l₁.length then listPrevIdx? l₁ P k
      else match listPrevIdx? l₂ P (k - l₁.length) with
        | some j => some (l₁.length + j)
        | none => listPrevIdx? l₁ P l₁.length := by
  apply ForMathlib.Option.eq_of_exists_mem_ge_iff
  intro a
  rw [exists_mem_listPrevIdx?_append_iff]
  by_cases hk : k ≤ l₁.length
  · simp [hk, Nat.sub_eq_zero_of_le hk, listPrevIdx?]
  · rw [ite_eq_right hk, listPrevIdx?_of_length_le (le_of_not_ge hk)]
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
    apply ForMathlib.Option.eq_of_exists_mem_ge_iff
    intro a
    simp only [exists_mem_max_iff, exists_mem_listPrevIdx?_iff, decide_eq_true_eq,
      List.mem_cons, and_or_left, exists_or]

/-- A hit in a concatenation of blocks reaches a lower bound precisely when some block's local
hit does, with the cutoff and the bound translated by the lengths of the preceding blocks. -/
theorem exists_mem_listPrevIdx?_flatMap_range_iff {B : ℕ → List α} {P : α → Bool} {k a b : ℕ} :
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

/-- The maximum of the answers `f t` over a list of keys `ts` reaches a lower bound `a` precisely
when some key's answer does. -/
theorem exists_mem_foldr_max_map_iff {ts : List ℕ} {f : ℕ → Option ℕ} {a : ℕ} :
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
  refine ForMathlib.Option.eq_of_exists_mem_ge_iff fun a => ?_
  rw [exists_mem_listPrevIdx?_flatMap_range_iff, exists_mem_foldr_max_map_iff]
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
    · simp [hm, listPrevIdx?_eq_none_of_forall (hcover t ht hm)]
  · simp [ht]

/-- If all matches lie in one block, only its local search and offset are needed. -/
theorem listPrevIdx?_flatMap_range_single {B : ℕ → List α} {k t : ℕ} (ht : t < k)
    (P : α → Bool) (bound : ℕ) (hother : ∀ s < k, s ≠ t → ∀ x ∈ B s, P x = false) :
    let off := ((List.range t).flatMap B).length
    listPrevIdx? ((List.range k).flatMap B) P bound =
      (listPrevIdx? (B t) P (bound - off)).map (off + ·) := by
  rw [listPrevIdx?_flatMap_range B k P bound [t] (by simpa using hother)]
  simp [ht]

/-! ### Searching for a key -/

section BEq

variable [BEq α] [LawfulBEq α]

/-- A key that does not occur in the list has no previous occurrence. -/
theorem listPrevIdx?_beq_eq_none {l : List α} {w : α} {k : ℕ} (h : w ∉ l) :
    listPrevIdx? l (· == w) k = none :=
  listPrevIdx?_eq_none_of_forall fun _ hx => beq_eq_false_iff_ne.mpr fun e => h (e ▸ hx)

/-- A key that does not occur in the right part is searched for in the left part, with the
cutoff clipped to its length. -/
theorem listPrevIdx?_append_beq {l r : List α} {w : α} {k : ℕ} (h : w ∉ r) :
    listPrevIdx? (l ++ r) (· == w) k = listPrevIdx? l (· == w) (min k l.length) := by
  rw [listPrevIdx?_append]
  split
  · rw [Nat.min_eq_left ‹_›]
  · rw [listPrevIdx?_beq_eq_none h, Nat.min_eq_right (by omega)]

/-- Searching a mapped list for a key whose only preimage among the members is `u` is searching
the original list for `u`. -/
theorem listPrevIdx?_map_beq {β : Type*} [BEq β] [LawfulBEq β] {f : α → β} {l : List α} {w : β}
    {u : α} {k : ℕ} (h : ∀ x ∈ l, f x = w ↔ x = u) :
    listPrevIdx? (l.map f) (· == w) k = listPrevIdx? l (· == u) k := by
  rw [listPrevIdx?_map]
  exact listPrevIdx?_congr fun x hx => by rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, h x hx]

/-- If `os` lists the positions of the key `w` in `l`, the last occurrence of `w` before the
cutoff is the largest listed position below it. -/
theorem listPrevIdx?_beq_eq_foldr_max {l : List α} {w : α} {os : List ℕ} (k : ℕ)
    (hos : ∀ o, o ∈ os ↔ o < l.length ∧ l[o]? = some w) :
    listPrevIdx? l (· == w) k = ((os.filter (· < k)).map some).foldr max none := by
  refine ForMathlib.Option.eq_of_exists_mem_ge_iff fun a => ?_
  rw [exists_mem_listPrevIdx?_iff, exists_mem_foldr_max_map_iff]
  simp only [List.mem_filter, hos, decide_eq_true_eq, Option.mem_def, Option.some.injEq,
    exists_eq_left', beq_iff_eq, exists_eq_right]
  exact exists_congr fun j =>
    ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨⟨⟨(List.getElem?_eq_some_iff.mp h₃).1, h₃⟩, h₂⟩, h₁⟩,
      fun ⟨⟨⟨_, h₃⟩, h₂⟩, h₁⟩ => ⟨h₁, h₂, h₃⟩⟩

/-- If, among the blocks `t < m` of `L t` renamed by `f t`, only block `q` reads the key `w`, and
it reads `w` only as `u`, the search for `w` is the search of `L q` for `u`, translated past the
earlier blocks. -/
theorem listPrevIdx?_flatMap_range_map_beq {β : Type*} [BEq β] [LawfulBEq β] {L : ℕ → List β}
    {f : ℕ → β → α} {m q : ℕ} {w : α} {u : β} (k : ℕ)
    (h : ∀ t < m, ∀ x ∈ L t, f t x = w ↔ t = q ∧ x = u) :
    listPrevIdx? ((List.range m).flatMap fun t => (L t).map (f t)) (· == w) k =
      if q < m then
        let off := ((List.range q).flatMap fun t => (L t).map (f t)).length
        (listPrevIdx? (L q) (· == u) (k - off)).map (off + ·)
      else none := by
  have other (t : ℕ) (ht : t < m) (hne : t ≠ q) : ∀ x ∈ (L t).map (f t), (x == w) = false := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact beq_eq_false_iff_ne.mpr fun e => hne ((h t ht y hy).mp e).1
  split
  · rw [listPrevIdx?_flatMap_range_single ‹q < m› _ k other,
      listPrevIdx?_map_beq fun x hx => by simpa using h q ‹q < m› x hx]
  · refine listPrevIdx?_eq_none_of_forall fun x hx => ?_
    obtain ⟨t, ht, hx⟩ := List.mem_flatMap.mp hx
    exact other t (List.mem_range.mp ht) (by grind) x hx

end BEq

end Cslib
