/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Data/List/GetD.lean`)

public import CslibFrontier.Init
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn

/-!
# Defaulted lookups

A defaulted lookup `l.getD i d` at an index `i < l.length` returns an entry of `l`. Statements
that read lists with `getD` use this to apply a property of all entries; the general case, where
the lookup may return the default, is `List.getD_mem_or`.

A lookup at a wire number `v`, counted from `1`, reads the same entry when `v` is first capped at
one past the length of the list: every index at or beyond the length reads the default. Programs
that receive `v` in binary cap it this way to bound it by the list.

## Main results

* `List.getD_mem`: `l.getD i d ∈ l` for `i < l.length`.
* `List.getD_congr_default`: `l.getD i d₁ = l.getD i d₂` for `i < l.length`.
* `List.getD_map_of_lt`: `(l.map f).getD i d₁ = f (l.getD i d₀)` for `i < l.length`.
* `List.getD_min_length_succ_sub_one`: capping the index at one past the end changes no lookup.
* `List.getD_append_replicate`: padding with copies of the default changes no lookup.
* `List.getD_append_singleton`: a lookup in `l ++ [a]`, by cases on the index.
* `List.getD_ofFn_append`: a lookup in `List.ofFn u ++ List.ofFn x`, by cases on the index.
* `List.getD_inj_of_nodup`: defaulted lookup on a `Nodup` list is injective on valid indices.
* `Cslib.ForMathlib.List.ext_getD`: lists of the same length with the same defaulted lookups
  are equal.
-/

public section

namespace List

/-- An in-range defaulted lookup returns an entry of the list, whatever the default. -/
theorem getD_mem {α : Type*} (d : α) {l : List α} {i : ℕ} (hi : i < l.length) :
    l.getD i d ∈ l := by
  rw [getD_eq_getElem _ _ hi]
  exact getElem_mem hi

/-- An in-range defaulted lookup is independent of the default value. -/
theorem getD_congr_default {α : Type*} {l : List α} {i : ℕ} (hi : i < l.length) (d₁ d₂ : α) :
    l.getD i d₁ = l.getD i d₂ := by
  rw [getD_eq_getElem _ _ hi, getD_eq_getElem _ _ hi]

/-- An in-range defaulted lookup on `l.map f` applies `f` to `l.getD i d₀`, whatever the
defaults. -/
theorem getD_map_of_lt {α β : Type*} (f : α → β) (l : List α) (d₀ : α) (d₁ : β)
    {i : ℕ} (hi : i < l.length) :
    (l.map f).getD i d₁ = f (l.getD i d₀) := by
  rw [getD_eq_getElem _ _ (by simp [hi]), getElem_map, getD_eq_getElem _ _ hi]

/-- Capping a wire number `v`, counted from `1`, at one past the end of the list changes no
defaulted lookup: indices at or beyond the length all read the default. -/
theorem getD_min_length_succ_sub_one {α : Type*} (l : List α) (d : α) (v : ℕ) :
    l.getD (min (l.length + 1) v - 1) d = l.getD (v - 1) d := by
  rcases Nat.le_total (l.length + 1) v with h | h
  · rw [Nat.min_eq_left h, Nat.add_sub_cancel, getD_eq_default _ _ (Nat.le_refl _),
      getD_eq_default _ _ (by omega)]
  · rw [Nat.min_eq_right h]

/-- Padding a list with copies of the default changes no defaulted lookup. -/
theorem getD_append_replicate {α : Type*} (l : List α) (d : α) (m j : ℕ) :
    (l ++ replicate m d).getD j d = l.getD j d := by
  rcases Nat.lt_or_ge j l.length with h | h
  · exact getD_append _ _ _ _ h
  · rw [getD_append_right _ _ _ _ h, getD_eq_default _ _ h]
    rcases Nat.lt_or_ge (j - l.length) m with h' | h'
    · exact getD_replicate d h'
    · exact getD_eq_default _ _ (by simpa using h')

/-- The entry `j` of a list with one more entry `a` at its end. -/
theorem getD_append_singleton {α : Type*} (l : List α) (a d : α) (j : ℕ) :
    (l ++ [a]).getD j d = if j < l.length then l.getD j d else if j = l.length then a else d := by
  split_ifs with h1 h2
  · exact getD_append _ _ _ _ h1
  · subst h2
    rw [getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
    rfl
  · rw [getD_append_right _ _ _ _ (by omega), getD_eq_default _ _ (by simp; omega)]

/-- The entry `j` of the entries of `u : Fin k → α` followed by those of `x : Fin n → α`: `u j`
for `j < k`, then `x (j - k)`, then the default. -/
theorem getD_ofFn_append {α : Type*} {k n : ℕ} (u : Fin k → α) (x : Fin n → α) (d : α) (j : ℕ) :
    (ofFn u ++ ofFn x).getD j d =
      if h : j < k then u ⟨j, h⟩ else if h' : j - k < n then x ⟨j - k, h'⟩ else d := by
  split_ifs with h1 h2
  · rw [getD_append _ _ _ _ (by simpa using h1), getD_eq_getElem _ _ (by simpa using h1),
      List.getElem_ofFn]
  · rw [getD_append_right _ _ _ _ (by simp; omega), length_ofFn,
      getD_eq_getElem _ _ (by simpa using h2), List.getElem_ofFn]
  · rw [getD_append_right _ _ _ _ (by simp; omega), length_ofFn,
      getD_eq_default _ _ (by simp; omega)]

/-- Defaulted lookup on a `Nodup` list is injective on valid indices `< l.length`. -/
theorem getD_inj_of_nodup {α : Type*} {l : List α} (hl : l.Nodup) (d : α) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (h : l.getD i d = l.getD j d) : i = j := by
  rw [getD_eq_getElem _ _ hi, getD_eq_getElem _ _ hj] at h
  exact (hl.getElem_inj_iff (hi := hi) (hj := hj)).mp h

end List

namespace Cslib.ForMathlib.List

/-- Lists of the same length that agree at every defaulted lookup below the length are equal. -/
theorem ext_getD {α : Type*} {l l' : List α} (d : α) (hl : l.length = l'.length)
    (h : ∀ j < l.length, l.getD j d = l'.getD j d) : l = l' :=
  _root_.List.ext_getElem hl fun j h₁ h₂ => by
    simpa [_root_.List.getD_eq_getElem?_getD, h₁, h₂] using h j h₁

end Cslib.ForMathlib.List
