/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Algebra/Order/BigOperators/Group/List.lean`)

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Algebra.Ring.Nat

/-!
# Constant bounds and nonnegativity for mapped list sums

Mathlib provides `List.sum_eq_length_nsmul`, `List.sum_le_length_nsmul`,
`List.length_nsmul_le_sum`, `List.sum_nonneg`, and `List.single_le_sum` on unmapped lists
`l : List M` (using `•` rather than `(l.length : R) * c`). This module gives the corresponding
mapped-list forms for `(l.map f).sum`, matching `Finset.sum_nonneg`, `Finset.single_le_sum`, and
`List.sum_le_sum`.

## Main results

* `List.sum_map_eq_length_mul`: if `f x = c` for all `x ∈ l`, then
  `(l.map f).sum = (l.length : R) * c`.
* `List.sum_map_le_length_mul`: if `f x ≤ c` for all `x ∈ l`, then
  `(l.map f).sum ≤ (l.length : R) * c`.
* `List.length_mul_le_sum_map`: if `c ≤ f x` for all `x ∈ l`, then
  `(l.length : R) * c ≤ (l.map f).sum`.
* `List.sum_map_nonneg`: if `0 ≤ f x` for all `x ∈ l`, then `0 ≤ (l.map f).sum`.
* `List.single_le_sum_map`: if `0 ≤ f x` for all `x ∈ l` and `a ∈ l`, then `f a ≤ (l.map f).sum`
  (the mapped form of `List.single_le_sum`, for ordered monoids where `0 ≤ f x` is not automatic).
* `Cslib.ForMathlib.List.sum_map_eq_sum_map_iff_of_le`: if `f x ≤ g x` for all `x ∈ l`, then
  `(l.map f).sum = (l.map g).sum` iff `f x = g x` for all `x ∈ l`.
-/

public section

namespace List

variable {α M R : Type*}

/-- If every entry of `l` maps to `c`, then `(l.map f).sum = (l.length : R) * c`. -/
theorem sum_map_eq_length_mul [NonAssocSemiring R] {l : List α} {f : α → R} {c : R}
    (h : ∀ x ∈ l, f x = c) : (l.map f).sum = (l.length : R) * c := by
  rw [map_congr_left h, map_const', sum_replicate, nsmul_eq_mul]

/-- If every entry of `l` satisfies `f x ≤ c`, then `(l.map f).sum ≤ (l.length : R) * c`. -/
theorem sum_map_le_length_mul [NonAssocSemiring R] [Preorder R] [AddLeftMono R] [AddRightMono R]
    {l : List α} {f : α → R} {c : R} (h : ∀ x ∈ l, f x ≤ c) :
    (l.map f).sum ≤ (l.length : R) * c := by
  simpa only [length_map, nsmul_eq_mul] using
    sum_le_length_nsmul (l.map f) c (forall_mem_map.mpr h)

/-- If every entry of `l` satisfies `c ≤ f x`, then `(l.length : R) * c ≤ (l.map f).sum`. -/
theorem length_mul_le_sum_map [NonAssocSemiring R] [Preorder R] [AddLeftMono R] [AddRightMono R]
    {l : List α} {f : α → R} {c : R} (h : ∀ x ∈ l, c ≤ f x) :
    (l.length : R) * c ≤ (l.map f).sum := by
  simpa only [length_map, nsmul_eq_mul] using
    length_nsmul_le_sum (l.map f) c (forall_mem_map.mpr h)

/-- If every entry of `l` satisfies `0 ≤ f x`, then `0 ≤ (l.map f).sum`. -/
theorem sum_map_nonneg [AddMonoid M] [Preorder M] [AddLeftMono M]
    {l : List α} {f : α → M} (h : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ (l.map f).sum :=
  sum_nonneg (forall_mem_map.mpr h)

/-- If every entry of `l` satisfies `0 ≤ f x` and `a ∈ l`, then `f a ≤ (l.map f).sum`. -/
theorem single_le_sum_map [AddCommMonoid M] [Preorder M] [IsOrderedAddMonoid M]
    {l : List α} {f : α → M} (hf : ∀ x ∈ l, 0 ≤ f x) {a : α} (ha : a ∈ l) :
    f a ≤ (l.map f).sum :=
  single_le_sum (forall_mem_map.mpr hf) (f a) (mem_map_of_mem ha)

end List

namespace Cslib.ForMathlib.List

/-- If `f x ≤ g x` for every `x ∈ l`, then `(l.map f).sum = (l.map g).sum` iff `f x = g x` for
every `x ∈ l` (the list analogue of `Finset.sum_eq_sum_iff_of_le`). -/
theorem sum_map_eq_sum_map_iff_of_le {α M : Type*} [AddCommMonoid M] [PartialOrder M]
    [IsOrderedCancelAddMonoid M] {l : List α} {f g : α → M} (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum = (l.map g).sum ↔ ∀ x ∈ l, f x = g x := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, List.mem_cons, forall_eq_or_imp]
    have hx := h x List.mem_cons_self
    have hl_all : ∀ y ∈ l, f y ≤ g y := fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hl : (l.map f).sum ≤ (l.map g).sum := List.sum_le_sum hl_all
    constructor
    · intro heq
      have hge_x : g x ≤ f x :=
        le_of_add_le_add_right <| (add_le_add le_rfl hl).trans_eq heq.symm
      have hge_l : (l.map g).sum ≤ (l.map f).sum :=
        le_of_add_le_add_left <| (add_le_add hx le_rfl).trans_eq heq.symm
      exact ⟨le_antisymm hx hge_x, (ih hl_all).mp (le_antisymm hl hge_l)⟩
    · rintro ⟨hxe, hle⟩
      rw [hxe, (ih hl_all).mpr hle]

end Cslib.ForMathlib.List
