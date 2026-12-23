/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Nat.Notation
public import Mathlib.Logic.Equiv.Defs

/-!
# Functions stored as arrays

A function on a finite type is stored as an array along a numbering of its domain. The programs on
temporal networks keep their tables in this way, so that an entry is computed once.

## Main definitions

* `store`, `fetch`: a function as an array, and back.
-/

@[expose] public section

namespace Cslib.Algorithms.TemporalNetworks

variable {α β : Type*} {c : ℕ}

/-- A function stored as an array, along a numbering of its domain. -/
def store (e : α ≃ Fin c) (f : α → β) : Vector β c :=
  .ofFn fun i => f (e.symm i)

/-- The function that an array stores. -/
def fetch (e : α ≃ Fin c) (v : Vector β c) (a : α) : β :=
  v[(e a).val]

@[simp]
theorem fetch_store (e : α ≃ Fin c) (f : α → β) : fetch e (store e f) = f := by
  funext a
  simp [fetch, store]

/-- Different functions are stored as different arrays. -/
theorem store_injective (e : α ≃ Fin c) :
    Function.Injective (store (β := β) e) :=
  Function.LeftInverse.injective (g := fetch e) (fetch_store e)

/-- Writing one entry of the array changes the function there. -/
theorem fetch_set [DecidableEq α] (e : α ≃ Fin c) (v : Vector β c) (a : α) (x : β) :
    fetch e (v.set (e a) x) = Function.update (fetch e v) a x := by
  funext b
  by_cases h : b = a
  · subst h
    simp [fetch]
  · have h' : (e a).val ≠ (e b).val := fun h' => h (e.injective (Fin.ext h')).symm
    simp [fetch, h, h']

end Cslib.Algorithms.TemporalNetworks
