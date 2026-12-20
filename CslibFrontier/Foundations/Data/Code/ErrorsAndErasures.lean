/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Basic

/-!
# Errors outside a set of erasures

When some coordinates of a received word are marked as erased, only the remaining coordinates
count as errors. `Cslib.Code.disagreementsOutside` is the set of these coordinates.
-/

public section

namespace Cslib.Code

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*} [∀ i, DecidableEq (β i)]

/-- The coordinates where the received word and a candidate differ outside the erasure set. -/
@[expose] def disagreementsOutside (erased : Finset ι) (w x : ∀ i, β i) : Finset ι :=
  univ.filter fun i => i ∉ erased ∧ w i ≠ x i

/-- No erased coordinate counts as an error. -/
theorem disjoint_disagreementsOutside (E : Finset ι) (w x : ∀ i, β i) :
    Disjoint E (disagreementsOutside E w x) :=
  disjoint_left.mpr fun _ hi hd => (mem_filter.mp hd).2.1 hi

/-- Every incorrect symbol lies in the union of erasures and observed disagreements. -/
theorem mem_union_disagreementsOutside_of_ne (E : Finset ι) {w c : ∀ i, β i} (i : ι)
    (hi : w i ≠ c i) : i ∈ E ∪ disagreementsOutside E w c := by
  by_cases h : i ∈ E
  · exact mem_union_left _ h
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h, hi⟩)

end Cslib.Code
