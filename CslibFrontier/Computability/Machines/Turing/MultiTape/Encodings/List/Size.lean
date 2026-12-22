/-
Copyright (c) 2026 Erik Demaine, Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Christian Reitwiessner, Samuel Schlesinger, Anton Kovsharov
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import Mathlib.Data.List.Flatten
import Mathlib.Tactic.Linarith

/-!
# Size bounds for readable list encodings

The `Turing.MultiTapeTM.SizedListEncoding` typeclass captures list encodings whose encoded length
dominates the list's length, every element's encoded length and every suffix's encoded length,
with instances for framed lists (`encList`) and raw bitstrings (`encBits`). This module also
establishes framed list encoding length bounds under elementwise size caps, sublists and
length-nonincreasing `List.map` operations.

## Main definitions

* `Turing.MultiTapeTM.SizedListEncoding`: lower-bound interface for list encodings covering list
  length, element lengths and suffix lengths.

## Main results

* `Turing.MultiTapeTM.length_encList_le`: upper bound `l.length * (2 * b + 1)` on the framed
  encoding length of a list whose elements have encoded length at most `b`.
* `Turing.MultiTapeTM.length_encList_sublist`: sublists do not increase framed list encoding
  length.
* `Turing.MultiTapeTM.length_encList_map_le`: monotonicity of framed list encoding length under
  length-nonincreasing elementwise maps.
* `Turing.MultiTapeTM.length_encList_flatten_le`: flattening a framed list of lists does not
  increase its encoded length.
-/

namespace Turing.MultiTapeTM

/-- A list encoding whose encoded lists are at least as long as their elements, their suffixes and
their lengths. -/
public class SizedListEncoding {α : Type*} (encA : α ↪ List Bool) (encL : List α ↪ List Bool) :
    Prop where
  /-- The encoded list is at least as long as its number of elements. -/
  length_le (l : List α) : l.length ≤ (encL l).length
  /-- The encoded list is at least as long as the encoding of any of its elements. -/
  length_elem_le (l : List α) : ∀ a ∈ l, (encA a).length ≤ (encL l).length
  /-- Dropping a prefix does not increase the encoded list length. -/
  length_drop_le (l : List α) (i : ℕ) : (encL (l.drop i)).length ≤ (encL l).length

/-- Framed list encodings satisfy the `SizedListEncoding` length lower bounds. -/
public instance {α : Type*} (enc : α ↪ List Bool) : SizedListEncoding enc (encList enc) where
  length_le := length_le_length_encList enc
  length_elem_le l a ha := by induction l <;> grind [encList_cons, length_delimit]
  length_drop_le l i := ((List.drop_sublist i l).flatMap (delimit ∘ enc)).length_le

/-- Raw bitstrings (`encBits`) satisfy the `SizedListEncoding` length lower bounds. -/
public instance : SizedListEncoding encBool encBits where
  length_le l := by simp
  length_elem_le l a ha := by
    simp only [encBool_apply, List.length_singleton, encBits_apply]
    exact List.length_pos_of_mem ha
  length_drop_le l i := by simp

variable {α : Type}

/-- A list of elements of bounded size has bounded size. -/
public lemma length_encList_le (enc : α ↪ List Bool) (l : List α) {b : ℕ}
    (h : ∀ a ∈ l, (enc a).length ≤ b) : (encList enc l).length ≤ l.length * (2 * b + 1) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h₁ := h a (List.mem_cons_self ..)
    have h₂ := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    simp only [encList_cons, List.length_append, length_delimit, List.length_cons]
    nlinarith

/-- Sublists do not increase framed list encoding length. -/
public lemma length_encList_sublist {α : Type*} (enc : α ↪ List Bool) {l₁ l₂ : List α}
    (h : List.Sublist l₁ l₂) : (encList enc l₁).length ≤ (encList enc l₂).length :=
  (h.flatMap (delimit ∘ enc)).length_le

/-- Elementwise encoding-length bounds lift across `List.map` on framed list encodings. -/
public lemma length_encList_map_le {α β : Type*} (ea : α ↪ List Bool) (eb : β ↪ List Bool)
    {f : α → β} {l : List α} (hf : ∀ x ∈ l, (eb (f x)).length ≤ (ea x).length) :
    (encList eb (l.map f)).length ≤ (encList ea l).length := by
  induction l with
  | nil => exact le_rfl
  | cons a ls ih => grind [encList_cons, length_delimit]

/-- Flattening a framed list of lists does not increase its encoded length. -/
public theorem length_encList_flatten_le {α : Type*} (enc : α ↪ List Bool) (ll : List (List α)) :
    (encList enc ll.flatten).length ≤ (encList (encList enc) ll).length := by
  induction ll with
  | nil => simp
  | cons l ls ih =>
    rw [List.flatten_cons, encList_append, encList_cons, List.length_append, List.length_append,
      length_delimit]
    exact Nat.add_le_add (Nat.le_succ_of_le (Nat.le_mul_of_pos_left _ (Nat.succ_pos 1))) ih

end Turing.MultiTapeTM
