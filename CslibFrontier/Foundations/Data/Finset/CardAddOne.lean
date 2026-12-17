/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib, Mathlib.Algebra.Order.BigOperators.Group.Finset)

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Unique value two when positive natural weights sum to card plus one

If a function `a : ι → ℕ` satisfies `1 ≤ a i` on every element of a finite set `S` and
`∑ i ∈ S, a i = S.card + 1`, then a unique element `j ∈ S` has `a j = 2` and every other element
of `S` has `a i = 1`.

## Main results

* `Cslib.ForMathlib.Finset.exists_eq_two_of_sum_eq_card_add_one`: a positive integer family on `S`
  summing to `S.card + 1` takes value `2` at a unique element of `S` and `1` elsewhere on `S`.
-/

public section

namespace Cslib.ForMathlib.Finset

/-- If a positive integer family on `S` sums to `S.card + 1`, a unique coordinate equals `2` and
all others in `S` equal `1`. -/
theorem exists_eq_two_of_sum_eq_card_add_one {ι : Type*} [DecidableEq ι]
    {S : Finset ι} {a : ι → ℕ} (hpos : ∀ i ∈ S, 1 ≤ a i) (hsum : ∑ i ∈ S, a i = S.card + 1) :
    ∃ j ∈ S, a j = 2 ∧ ∀ i ∈ S.erase j, a i = 1 := by
  obtain ⟨j, hj, hj1⟩ : ∃ j ∈ S, 1 < a j := by
    refine Finset.exists_lt_of_sum_lt ?_
    rw [Finset.sum_const_nat (fun _ _ => rfl), mul_one, hsum]
    exact Nat.lt_succ_self S.card
  have hrest : S.card - 1 ≤ ∑ i ∈ S.erase j, a i := by
    have hge := Finset.sum_le_sum (s := S.erase j) fun i hi =>
      hpos i (Finset.mem_erase.mp hi).right
    rwa [Finset.sum_const_nat (fun _ _ => rfl), mul_one, Finset.card_erase_of_mem hj] at hge
  have hsp := hsum
  rw [← Finset.add_sum_erase S a hj] at hsp
  have hposS : 1 ≤ S.card := Finset.card_pos.mpr ⟨j, hj⟩
  have hsum_ej : ∑ i ∈ S.erase j, a i = ∑ _i ∈ S.erase j, (1 : ℕ) := by
    rw [Finset.sum_const_nat (fun _ _ => rfl), mul_one, Finset.card_erase_of_mem hj]
    omega
  have hall := (Finset.sum_eq_sum_iff_of_le (fun i hi => hpos i (Finset.mem_erase.mp hi).right)).mp
    hsum_ej.symm
  exact ⟨j, hj, by omega, fun i hi => (hall i hi).symm⟩

end Cslib.ForMathlib.Finset
