/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.AcceptCount

/-!
# At most one accepted string

If any two strings of length `n` that `V (a, ·)` accepts are equal, then at most one string of
length `n` is accepted (`Cslib.Complexity.acceptCount_le_one`): the count of `UP` machines is at
most one.

## Main results

* `Cslib.Complexity.acceptCount_le_one`: unambiguous acceptance gives a count of at most one.
-/

public section

namespace Cslib.Complexity

variable {α : Type*} {V : α × List Bool → Bool} {a : α} {n : ℕ}

/-- If any two accepted strings of length `n` are equal, then at most one string is accepted. -/
theorem acceptCount_le_one (h : ∀ y y' : List Bool, y.length = n → y'.length = n →
    V (a, y) = true → V (a, y') = true → y = y') : acceptCount V a n ≤ 1 := by
  rw [acceptCount, Finset.card_le_one]
  intro w₁ h₁ w₂ h₂
  exact List.ofFn_injective (h _ _ List.length_ofFn List.length_ofFn
    (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2)

end Cslib.Complexity
