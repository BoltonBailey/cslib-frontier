/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.PartialAssignment

/-!
# Partial assignments read from lists of optional bits

`PartialAssignment.ofOptionList` reads a partial assignment on `Fin m` from a list of
`Option Bool` entries, leaving indices beyond the list length free.
-/

@[expose] public section

namespace Cslib.BitString.PartialAssignment

/-- The partial assignment on `Fin m` read from a list `ρ : List (Option Bool)` (entries beyond
`ρ.length` are left free). -/
def ofOptionList {m : ℕ} (ρ : List (Option Bool)) : PartialAssignment (Fin m) :=
  fun i => ρ.getD i.val none

/-- Coordinate evaluation of `PartialAssignment.ofOptionList`. -/
@[simp, scoped grind =]
theorem ofOptionList_apply {m : ℕ} (ρ : List (Option Bool)) (i : Fin m) :
    (ofOptionList (m := m) ρ) i = ρ.getD i.val none :=
  rfl

end Cslib.BitString.PartialAssignment
