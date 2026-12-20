/-
Copyright (c) 2026 pjscruggs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: pjscruggs
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset

/-!
# Recovering subsets from intersection counts

A test `A j` reports how many elements of an unknown subset belong to it. If membership
on a set of positions is already known, restrict the unknown subset to the remaining
positions `U`. Test `j` then has at most `(A j ∩ U).card + 1` possible counts.

## Main results

* `Cslib.exists_ne_of_prod_card_inter_lt` gives two distinct subsets of `U` agreeing
  on every test when the product of these bounds is too small.
-/

public section

namespace Cslib

open Finset

/-- If the product of the numbers of possible intersection counts is smaller than the
number of subsets of `U`, two different subsets of `U` give identical counts on all tests. -/
theorem exists_ne_of_prod_card_inter_lt {α ι : Type*} [DecidableEq α] [Fintype ι]
    (U : Finset α) (A : ι → Finset α)
    (h : ∏ j, ((A j ∩ U).card + 1) < 2 ^ U.card) :
    ∃ s ⊆ U, ∃ t ⊆ U, s ≠ t ∧ ∀ j, (A j ∩ s).card = (A j ∩ t).card := by
  classical
  let counts (s : Finset α) (j : ι) := (A j ∩ s).card
  let profiles := Fintype.piFinset fun j => range ((A j ∩ U).card + 1)
  have small : profiles.card < U.powerset.card := by
    simpa only [profiles, Fintype.card_piFinset, card_range, card_powerset] using h
  have maps : Set.MapsTo counts U.powerset profiles := by
    intro s hs
    exact Fintype.mem_piFinset.mpr fun j => mem_range.mpr <| Nat.lt_succ_of_le <|
      card_le_card (inter_subset_inter Subset.rfl (mem_powerset.mp hs))
  obtain ⟨s, hs, t, ht, ne, eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to small maps
  exact ⟨s, mem_powerset.mp hs, t, mem_powerset.mp ht, ne, congrFun eq⟩

end Cslib
