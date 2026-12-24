/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate (Mathlib Data/List)

public import CslibFrontier.Init
public import Batteries.Data.List.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.SplitLengths
import Batteries.Data.List.Scan

/-!
# Literal positions in a flat-mapped list

A position in a selected block is shifted by the length of the actual preceding blocks.
The intervals are bounded, disjoint and exhaustive, even when some blocks are empty or
values repeat. The getter retains the selected occurrence rather than locating its value.
`List.exists_eq_append_cons_of_lt_sum_map` gives the corresponding split for weighted lists,
`Cslib.ForMathlib.List.splitLengths_eq_zip_partialSums_dropLast`,
`Cslib.ForMathlib.List.sum_take_ofFn_eq`, `Cslib.ForMathlib.List.partialSums_dropLast_ofFn`, and
`Cslib.ForMathlib.List.splitLengths_spec` relate Mathlib's `List.splitLengths` to Batteries'
`List.partialSums` and `finSigmaFinEquiv`,
`Cslib.ForMathlib.List.getElem_splitLengths_replicate` reads one block of a uniform split, and
`Cslib.ForMathlib.List.getElem_flatten_of_finSigmaFinEquiv` indexes into flattened block lists via
`finSigmaFinEquiv`.
-/

public section

namespace List

variable {α β : Type*}

/-- The selected block's actual prefix offset gives a valid flat-list position. -/
theorem flatMap_prefix_add_lt (l : List α) (f : α → List β) {i j : ℕ}
    (hi : i < l.length) (hj : j < (f l[i]).length) :
    ((l.take i).flatMap f).length + j < (l.flatMap f).length := by
  have hp := ((take_prefix (i + 1) l).flatMap f).length_le
  rw [take_succ_eq_append_getElem hi, flatMap_append, flatMap_singleton, length_append] at hp
  omega

/-- Reading a flat-list position at its prefix offset reads the original selected block. -/
theorem getElem_flatMap_prefix_add (l : List α) (f : α → List β) {i j : ℕ}
    (hi : i < l.length) (hj : j < (f l[i]).length) :
    (l.flatMap f)[((l.take i).flatMap f).length + j]'(flatMap_prefix_add_lt l f hi hj) =
      (f l[i])[j] := by
  have hp := (take_prefix (i + 1) l).flatMap f
  have hb : ((l.take i).flatMap f).length + j < ((l.take (i + 1)).flatMap f).length := by
    rw [take_succ_eq_append_getElem hi, flatMap_append, flatMap_singleton, length_append]
    omega
  rw [← hp.getElem hb]
  simp only [take_succ_eq_append_getElem hi, flatMap_append, flatMap_singleton,
    getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- Taking a prefix through a selected block retains all earlier blocks and precisely the
selected local prefix. The selected block may be empty. -/
theorem take_flatMap_prefix_add (l : List α) (f : α → List β) {i j : ℕ}
    (hi : i < l.length) (hj : j ≤ (f l[i]).length) :
    (l.flatMap f).take (((l.take i).flatMap f).length + j) =
      (l.take i).flatMap f ++ (f l[i]).take j := by
  have hp := (take_prefix (i + 1) l).flatMap f
  rw [take_succ_eq_append_getElem hi, flatMap_append, flatMap_singleton] at hp
  obtain ⟨suffix, he⟩ := hp
  rw [← he, append_assoc, take_append, Nat.add_sub_cancel_left]
  rw [take_of_length_le (Nat.le_add_right _ _), take_append_of_le_length hj]

/-- The interval of any earlier block ends before every position of a later block. -/
theorem flatMap_prefix_add_lt_of_lt (l : List α) (f : α → List β) {i j k q : ℕ}
    (hi : i < l.length) (hj : j < (f l[i]).length) (hik : i < k) :
    ((l.take i).flatMap f).length + j < ((l.take k).flatMap f).length + q := by
  have hp := ((take_prefix_take_left (l := l) (Nat.succ_le_of_lt hik)).flatMap f).length_le
  rw [take_succ_eq_append_getElem hi, flatMap_append, flatMap_singleton, length_append] at hp
  omega

/-- Flat positions retain their original block and local position, independently of values. -/
theorem flatMap_prefix_add_injective (l : List α) (f : α → List β)
    {i j k q : ℕ} (hi : i < l.length) (hj : j < (f l[i]).length)
    (hk : k < l.length) (hq : q < (f l[k]).length)
    (he : ((l.take i).flatMap f).length + j = ((l.take k).flatMap f).length + q) :
    i = k ∧ j = q := by
  have hik : i = k := by
    rcases lt_trichotomy i k with h | h | h
    · have := flatMap_prefix_add_lt_of_lt (q := q) l f hi hj h
      omega
    · exact h
    · have := flatMap_prefix_add_lt_of_lt (q := j) l f hk hq h
      omega
  exact ⟨hik, by subst k; omega⟩

/-- Every flat-list position lies in an actual block at its literal prefix offset.
Empty blocks supply no positions, and no distinctness assumption on values is used. -/
theorem exists_flatMap_prefix_add (l : List α) (f : α → List β) {index : ℕ}
    (hindex : index < (l.flatMap f).length) :
    ∃ (i : ℕ) (hi : i < l.length) (j : ℕ), j < (f l[i]).length ∧
      index = ((l.take i).flatMap f).length + j := by
  induction l generalizing index with
  | nil => simp at hindex
  | cons a l ih =>
    by_cases ha : index < (f a).length
    · exact ⟨0, by simp, index, ha, by simp⟩
    · have hb : index - (f a).length < (l.flatMap f).length := by
        simp only [flatMap_cons, length_append] at hindex
        omega
      obtain ⟨i, hi, j, hj, he⟩ := ih hb
      refine ⟨i + 1, by simpa only [length_cons] using Nat.succ_lt_succ hi, j, hj, ?_⟩
      simp only [take_succ_cons, flatMap_cons, length_append]
      omega

/-- An index below the total weight of a list selects an element and an offset
within its weight, following the weight of the preceding elements. -/
theorem exists_eq_append_cons_of_lt_sum_map (l : List α)
    (weight : α → ℕ) {i : ℕ} (hi : i < (l.map weight).sum) :
    ∃ (before : List α) (x : α) (after : List α) (k : Fin (weight x)),
      l = before ++ x :: after ∧ i = (before.map weight).sum + k.val := by
  let block (x : α) := replicate (weight x) ()
  have length (xs : List α) : (xs.flatMap block).length = (xs.map weight).sum := by
    simp only [length_flatMap, block, length_replicate]
  obtain ⟨j, hj, k, hk, offset⟩ :=
    exists_flatMap_prefix_add l block (by rwa [length])
  rw [length] at offset
  refine ⟨l.take j, l[j], l.drop (j + 1), ⟨k, by simpa only [block, length_replicate] using hk⟩,
    ?_, offset⟩
  rw [← drop_eq_getElem_cons hj, take_append_drop]

end List

namespace Cslib.ForMathlib.List

/-- Closed form of `List.splitLengths` in terms of `List.partialSums` and `List.dropLast`. -/
theorem splitLengths_eq_zip_partialSums_dropLast {β : Type*} (lens : List ℕ) (xs : List β) :
    lens.splitLengths xs =
      (lens.partialSums.dropLast.zip lens).map fun p => (xs.drop p.1).take p.2 := by
  induction lens generalizing xs with
  | nil => simp
  | cons n ns ih =>
    rw [List.splitLengths_cons, ih (xs.drop n), List.partialSums_cons,
      List.dropLast_cons_of_ne_nil (by simp), ← List.map_dropLast, List.zip_cons_cons,
      List.map_cons, List.drop_zero, List.zip_map_left, List.map_map]
    simp [Function.comp_def, List.drop_drop]

/-- Summing the first `k ≤ N` entries of `List.ofFn f` equals the restricted `Fin k` sum. -/
theorem sum_take_ofFn_eq {N : ℕ} (f : Fin N → ℕ) {k : ℕ} (hk : k ≤ N) :
    ((List.ofFn f).take k).sum = ∑ j : Fin k, f (Fin.castLE hk j) := by
  have htake : (List.ofFn f).take k = List.ofFn fun j : Fin k => f (Fin.castLE hk j) := by
    refine List.ext_getElem (by simp [hk]) fun u hu _ => ?_
    simp only [List.length_take, List.length_ofFn, Nat.min_eq_left hk] at hu
    simp
  rw [htake, List.sum_ofFn]

/-- Dropping the last entry of `(List.ofFn d).partialSums` gives the prefix sums strictly before
each index `i : Fin N`. -/
theorem partialSums_dropLast_ofFn {N : ℕ} (d : Fin N → ℕ) :
    (List.ofFn d).partialSums.dropLast =
      List.ofFn fun i : Fin N => ∑ j : Fin i.val, d (Fin.castLE i.isLt.le j) := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  have hi' : i < N := by simpa using hi
  rw [List.getElem_dropLast hi, List.getElem_partialSums, List.getElem_ofFn]
  exact sum_take_ofFn_eq d hi'.le

/-- Specification of `List.splitLengths` on tabulated block lengths `List.ofFn d`. -/
theorem splitLengths_spec {β : Type*} {N : ℕ} (sol : List β) (d : Fin N → ℕ)
    (hsol : ∑ i : Fin N, d i ≤ sol.length) (dflt : β) :
    ((List.ofFn d).splitLengths sol).length = N ∧
      ∀ p : Fin N, (((List.ofFn d).splitLengths sol).getD p.val []).length = d p ∧
        ∀ r : Fin (d p), ∃ hlt : (finSigmaFinEquiv ⟨p, r⟩ : ℕ) < sol.length,
          (((List.ofFn d).splitLengths sol).getD p.val []).getD r.val dflt =
            sol[(finSigmaFinEquiv ⟨p, r⟩ : ℕ)] := by
  have hlen : ((List.ofFn d).splitLengths sol).length = N := by simp
  have hpref := partialSums_dropLast_ofFn d
  have hsplit := splitLengths_eq_zip_partialSums_dropLast (List.ofFn d) sol
  refine ⟨hlen, fun p => ?_⟩
  have htake_le : ∑ j : Fin p.val, d (Fin.castLE p.isLt.le j) + d p ≤ ∑ i : Fin N, d i := by
    rw [← sum_take_ofFn_eq d p.isLt.le, ← List.sum_ofFn,
      ← List.sum_take_add_sum_drop (List.ofFn d) p.val]
    have hdrop : d p ≤ ((List.ofFn d).drop p.val).sum := by
      rw [List.drop_eq_getElem_cons (by simp [p.isLt]), List.sum_cons, List.getElem_ofFn]
      exact Nat.le_add_right _ _
    omega
  have hget_p : ((List.ofFn d).splitLengths sol).getD p.val [] =
      (sol.drop (∑ j : Fin p.val, d (Fin.castLE p.isLt.le j))).take (d p) := by
    simp [List.getD_eq_getElem?_getD, hsplit, hpref, p.isLt]
  refine ⟨?_, fun r => ?_⟩
  · rw [hget_p, List.length_take, List.length_drop]
    omega
  have hlt : (finSigmaFinEquiv ⟨p, r⟩ : ℕ) < sol.length :=
    lt_of_lt_of_le (finSigmaFinEquiv ⟨p, r⟩).isLt hsol
  refine ⟨hlt, ?_⟩
  rw [hget_p, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt r.isLt, List.getElem?_drop,
    show ∑ j : Fin p.val, d (Fin.castLE p.isLt.le j) + r.val = (finSigmaFinEquiv ⟨p, r⟩ : ℕ) by
      simp [finSigmaFinEquiv_apply],
    List.getElem?_eq_getElem hlt, Option.getD_some]

/-- Block `i` of `l` cut into `m` blocks of length `k` is the `k` entries from `k * i` on. -/
theorem getElem_splitLengths_replicate {β : Type*} {k m i : ℕ} (l : List β) (hi : i < m) :
    ((List.replicate m k).splitLengths l)[i]'(by simpa using hi) = (l.drop (k * i)).take k := by
  induction i generalizing m l with
  | zero =>
    cases m with
    | zero => simp at hi
    | succ m => simp [List.replicate_succ]
  | succ i ih =>
    cases m with
    | zero => simp at hi
    | succ m =>
      simp only [List.replicate_succ, List.splitLengths_cons, List.getElem_cons_succ]
      rw [ih _ (Nat.lt_of_succ_lt_succ hi), List.drop_drop, Nat.mul_succ, Nat.add_comm]

/-- Flattening block index equivalence matching `finSigmaFinEquiv`. -/
theorem getElem_flatten_of_finSigmaFinEquiv {β : Type*} {m : ℕ} {d : Fin m → ℕ}
    (ls : List (List β)) (hlen : ls.length = m) (hsub : ∀ i : Fin m, ls[i.val].length = d i)
    (k : (i : Fin m) × Fin (d i)) :
    ∃ (hlt₁ : (finSigmaFinEquiv k : ℕ) < ls.flatten.length)
      (hlt₂ : (k.2 : ℕ) < ls[k.1.val].length),
      ls.flatten[(finSigmaFinEquiv k : ℕ)] = ls[k.1.val][(k.2 : ℕ)] := by
  rcases k with ⟨i, r⟩
  have hi : i.val < ls.length := hlen.symm ▸ i.isLt
  have hr : r.val < ls[i.val].length := (hsub i).symm ▸ r.isLt
  have hmap : ls.map List.length = List.ofFn d :=
    List.ext_getElem (by simp [hlen]) fun j hj _ => by
      simpa using hsub ⟨j, by simpa [hlen] using hj⟩
  have hoff :
      (ls.take i.val).flatten.length + r.val = (finSigmaFinEquiv ⟨i, r⟩ : ℕ) := by
    rw [List.length_flatten, List.map_take, hmap, sum_take_ofFn_eq _ i.isLt.le,
      finSigmaFinEquiv_apply]
  have hlt := List.flatMap_prefix_add_lt ls id hi hr
  have hget := List.getElem_flatMap_prefix_add ls id hi hr
  simp only [List.flatMap_id, id_eq, hoff] at hlt hget
  exact ⟨hlt, hr, hget⟩

end Cslib.ForMathlib.List
