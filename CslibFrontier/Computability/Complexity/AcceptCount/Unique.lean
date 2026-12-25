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
* `Cslib.Complexity.eq_of_acceptCount_le_one`: at most one accepted string gives equality of any
  two accepted strings of the same length.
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

/-- If at most one string of length `n` is accepted, then any two accepted strings of length `n`
are equal. -/
theorem eq_of_acceptCount_le_one (h : acceptCount V a n ≤ 1) {y₁ y₂ : List Bool}
    (hy₁ : y₁.length = n) (hVy₁ : V (a, y₁) = true)
    (hy₂ : y₂.length = n) (hVy₂ : V (a, y₂) = true) : y₁ = y₂ := by
  let f₁ : Fin n → Bool := fun i => y₁[i.val]'(by omega)
  let f₂ : Fin n → Bool := fun i => y₂[i.val]'(by omega)
  have hf₁ : List.ofFn f₁ = y₁ := List.ext_getElem (by simp [hy₁]) fun _ _ _ => by simp [f₁]
  have hf₂ : List.ofFn f₂ = y₂ := List.ext_getElem (by simp [hy₂]) fun _ _ _ => by simp [f₂]
  have heq : f₁ = f₂ := Finset.card_le_one.mp h
    f₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hf₁]⟩)
    f₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hf₂]⟩)
  rw [← hf₁, ← hf₂, heq]

end Cslib.Complexity
