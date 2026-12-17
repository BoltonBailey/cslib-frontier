/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, Mathlib.Algebra.Order.BigOperators.Ring.Finset)

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Strict constant bounds and averaging for finite sums

Mathlib provides non-strict constant bounds (`Finset.sum_le_card_nsmul`,
`Finset.card_nsmul_le_sum`) and two-function averaging (`Finset.exists_le_of_sum_le`,
`Finset.exists_lt_of_sum_lt`). This module supplies their division-free constant-threshold
counterparts over any ordered `NonAssocSemiring` (covering `ℕ`, `ℤ`, `ℚ`, `ℝ`, `ℝ≥0`, and
`ℝ≥0∞` where applicable), together with the nonnegativity-free positivity witness
`Finset.exists_pos_of_sum_pos`.

## Main results

* `Finset.sum_lt_card_mul`, `Finset.card_mul_lt_sum`: strict pointwise bounds against a constant
  on a nonempty finset imply strict bounds against `(#s : R) * c`.
* `Finset.exists_le_of_card_mul_le_sum`, `Finset.exists_le_of_sum_le_card_mul`: on a nonempty
  finset, a sum bound against `(#s : R) * c` witnesses an element meeting `c`.
* `Finset.exists_lt_of_card_mul_lt_sum`, `Finset.exists_lt_of_sum_lt_card_mul`: a strict sum
  bound against `(#s : R) * c` witnesses an element strictly beyond `c` (requiring neither
  nonemptiness nor cancellation).
* `Finset.exists_pos_of_sum_pos`: a positive finite sum contains a positive term, without
  requiring nonnegativity of the remaining terms.
-/

public section

namespace Finset

private theorem sum_lt_card_nsmul {ι M : Type*} [AddCommMonoid M] [Preorder M]
    [AddLeftStrictMono M] {s : Finset ι} {f : ι → M} {c : M}
    (hs : s.Nonempty) (h : ∀ x ∈ s, f x < c) : ∑ x ∈ s, f x < #s • c := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa [one_nsmul] using h a (mem_singleton_self a)
  | cons a s ha hs ih =>
    rw [sum_cons, card_cons, add_nsmul, one_nsmul, add_comm]
    exact add_lt_add (ih fun x hx => h x (mem_cons_of_mem hx)) (h a (mem_cons_self a s))

/-- If every term of `f` on a nonempty finset `s` is strictly less than `c`, then
`∑ x ∈ s, f x < (#s : R) * c`. -/
theorem sum_lt_card_mul {ι R : Type*} [NonAssocSemiring R] [Preorder R] [AddLeftStrictMono R]
    {s : Finset ι} {f : ι → R} {c : R} (hs : s.Nonempty) (h : ∀ x ∈ s, f x < c) :
    ∑ x ∈ s, f x < (#s : R) * c :=
  (sum_lt_card_nsmul hs h).trans_eq (nsmul_eq_mul ..)

/-- If every term of `f` on a nonempty finset `s` is strictly greater than `c`, then
`(#s : R) * c < ∑ x ∈ s, f x`. -/
theorem card_mul_lt_sum {ι R : Type*} [NonAssocSemiring R] [Preorder R] [AddLeftStrictMono R]
    {s : Finset ι} {f : ι → R} {c : R} (hs : s.Nonempty) (h : ∀ x ∈ s, c < f x) :
    (#s : R) * c < ∑ x ∈ s, f x :=
  (nsmul_eq_mul ..).symm.trans_lt (sum_lt_card_nsmul (M := Rᵒᵈ) hs h)

/-- Division-free averaging (lower bound): if `s` is nonempty and `(#s : R) * c ≤ ∑ x ∈ s, f x`,
then some `x ∈ s` satisfies `c ≤ f x`. -/
theorem exists_le_of_card_mul_le_sum {ι R : Type*} [NonAssocSemiring R] [LinearOrder R]
    [AddLeftStrictMono R] {s : Finset ι} {f : ι → R} {c : R}
    (hs : s.Nonempty) (h : (#s : R) * c ≤ ∑ x ∈ s, f x) :
    ∃ x ∈ s, c ≤ f x := by
  by_contra! hlt
  exact h.not_gt (sum_lt_card_mul hs hlt)

/-- Division-free averaging (upper bound): if `s` is nonempty and `∑ x ∈ s, f x ≤ (#s : R) * c`,
then some `x ∈ s` satisfies `f x ≤ c`. -/
theorem exists_le_of_sum_le_card_mul {ι R : Type*} [NonAssocSemiring R] [LinearOrder R]
    [AddLeftStrictMono R] {s : Finset ι} {f : ι → R} {c : R}
    (hs : s.Nonempty) (h : ∑ x ∈ s, f x ≤ (#s : R) * c) :
    ∃ x ∈ s, f x ≤ c := by
  by_contra! hlt
  exact h.not_gt (card_mul_lt_sum hs hlt)

/-- Strict division-free averaging (lower bound): if `(#s : R) * c < ∑ x ∈ s, f x`, then some
`x ∈ s` satisfies `c < f x`. -/
theorem exists_lt_of_card_mul_lt_sum {ι R : Type*} [NonAssocSemiring R] [LinearOrder R]
    [AddLeftMono R] {s : Finset ι} {f : ι → R} {c : R}
    (h : (#s : R) * c < ∑ x ∈ s, f x) :
    ∃ x ∈ s, c < f x := by
  by_contra! hle
  exact h.not_ge ((sum_le_card_nsmul s f c hle).trans_eq (nsmul_eq_mul ..))

/-- Strict division-free averaging (upper bound): if `∑ x ∈ s, f x < (#s : R) * c`, then some
`x ∈ s` satisfies `f x < c`. -/
theorem exists_lt_of_sum_lt_card_mul {ι R : Type*} [NonAssocSemiring R] [LinearOrder R]
    [AddLeftMono R] {s : Finset ι} {f : ι → R} {c : R}
    (h : ∑ x ∈ s, f x < (#s : R) * c) :
    ∃ x ∈ s, f x < c := by
  by_contra! hle
  exact h.not_ge ((nsmul_eq_mul ..).symm.trans_le (card_nsmul_le_sum s f c hle))

/-- If a finite sum is strictly positive, then at least one term is strictly positive. -/
theorem exists_pos_of_sum_pos {ι M : Type*} [AddCommMonoid M] [LinearOrder M]
    [AddLeftMono M] {s : Finset ι} {f : ι → M} (h : 0 < ∑ x ∈ s, f x) :
    ∃ x ∈ s, 0 < f x := by
  by_contra! hle
  exact h.not_ge (sum_nonpos hle)

end Finset
