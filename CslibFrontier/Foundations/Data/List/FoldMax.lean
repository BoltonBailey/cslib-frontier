/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Order.Defs.LinearOrder
import Mathlib.Data.List.MinMax
import Mathlib.Order.Nat

/-!
# Bounds for list maximum folds

## Main results

* `List.le_foldl_max_self`: folding `max` never decreases the initial accumulator.
* `List.mem_le_foldl_max`: every element of `l` is bounded above by `l.foldl max a`.
* `Cslib.ForMathlib.List.getD_le_foldl_max`: so is every lookup `l.getD j a` with default `a`.
* `List.foldl_max_le`: `l.foldl max a ≤ b` whenever `a ≤ b` and every element of `l` is `≤ b`.
* `List.foldr_map_max_le_iff`: a zero-seeded maximum of mapped natural numbers is at most a
  bound exactly when every mapped value is at most that bound.
-/

public section

namespace List

section LinearOrder

variable {α : Type*} [LinearOrder α]

/-- Folding `max` across `l` never decreases the initial accumulator `a`. -/
theorem le_foldl_max_self (l : List α) (a : α) : a ≤ l.foldl max a :=
  List.le_max_of_mem (l := a :: l) List.mem_cons_self

/-- Every element of `l` is bounded above by `l.foldl max a`. -/
theorem mem_le_foldl_max {l : List α} {a x : α} (hx : x ∈ l) : x ≤ l.foldl max a :=
  List.le_max_of_mem (List.mem_cons_of_mem a hx)

/-- `l.foldl max a ≤ b` whenever `a ≤ b` and every element of `l` is at most `b`. -/
theorem foldl_max_le {l : List α} {a b : α} (ha : a ≤ b) (hl : ∀ x ∈ l, x ≤ b) :
    l.foldl max a ≤ b :=
  (List.max_le_iff (List.cons_ne_nil a l)).mpr (List.forall_mem_cons.mpr ⟨ha, hl⟩)

end LinearOrder

/-- The maximum of the natural numbers obtained by mapping `f` over `l`, with value zero on
the empty list, is at most `b` exactly when `f` is at most `b` on every element of `l`. -/
theorem foldr_map_max_le_iff {α : Type*} {l : List α} {b : ℕ} (f : α → ℕ) :
    (l.map f).foldr max 0 ≤ b ↔ ∀ x ∈ l, f x ≤ b :=
  ⟨fun h _ hx => (List.le_max_of_le (List.mem_map_of_mem (f := f) hx) le_rfl).trans h,
    fun h => List.max_le_of_forall_le _ _ (List.forall_mem_map.mpr h)⟩

end List

namespace Cslib.ForMathlib.List

variable {α : Type*} [LinearOrder α]

/-- Every lookup in `l` with default `a`, including past its end, is at most `l.foldl max a`. -/
theorem getD_le_foldl_max (l : List α) (j : ℕ) (a : α) : l.getD j a ≤ l.foldl max a := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[j]? with
  | none => exact List.le_foldl_max_self l a
  | some x => exact List.mem_le_foldl_max (List.mem_of_getElem? h)

end Cslib.ForMathlib.List
