/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger, Daniel M. Borkhus
-/

module
-- upstream: candidate (Mathlib, additions to `Mathlib/Data/Finsupp/Multiset`)

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Finsupp.Basic

import Mathlib.Data.Finsupp.Multiset

/-!
# Exponent vectors of weighted degree at most two

An `ℕ`-valued finitely supported function whose values sum to at most two is zero, a single `1`, or
a sum of two `1`s (`Cslib.ForMathlib.Finsupp.eq_zero_or_single_or_add_single_of_sum_le_two`). A
square is two copies of one variable:
`Finsupp.single i 2 = Finsupp.single i 1 + Finsupp.single i 1`.

## Main results

* `Cslib.ForMathlib.Finsupp.eq_zero_or_single_or_add_single_of_sum_le_two`: the shape of an
  exponent of weighted degree at most two.
-/

public section

open Finsupp

namespace Cslib.ForMathlib.Finsupp

/-- An `ℕ`-valued finitely supported function whose values sum to at most `2` is zero, a single
`1`, or a sum of two `1`s. A square is `single i 2 = single i 1 + single i 1`. -/
theorem eq_zero_or_single_or_add_single_of_sum_le_two {ι : Type*} {m : ι →₀ ℕ}
    (hm : m.sum (fun _ k => k) ≤ 2) :
    m = 0 ∨ (∃ i, m = single i 1) ∨ (∃ i j, m = single i 1 + single j 1) := by
  classical
  rw [← Finsupp.toMultiset_toFinsupp m]
  have hc : Multiset.card (Finsupp.toMultiset m) ≤ 2 := (Finsupp.card_toMultiset m).trans_le hm
  obtain h | h | h : Multiset.card (Finsupp.toMultiset m) = 0 ∨
      Multiset.card (Finsupp.toMultiset m) = 1 ∨ Multiset.card (Finsupp.toMultiset m) = 2 := by
    omega
  · simp [Multiset.card_eq_zero.1 h]
  · obtain ⟨a, ha⟩ := Multiset.card_eq_one.1 h
    exact Or.inr (Or.inl ⟨a, by rw [ha, Multiset.toFinsupp_singleton]⟩)
  · obtain ⟨a, b, ha⟩ := Multiset.card_eq_two.1 h
    refine Or.inr (Or.inr ⟨a, b, ?_⟩)
    rw [ha, Multiset.insert_eq_cons, ← Multiset.singleton_add, Multiset.toFinsupp_add,
      Multiset.toFinsupp_singleton, Multiset.toFinsupp_singleton]

end Cslib.ForMathlib.Finsupp
