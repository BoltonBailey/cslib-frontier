/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Data/List/Basic.lean`)

public import CslibFrontier.Init

/-!
# Iterated `List.flatMap` distributivity

Basic distributivity identities for iterating `fun L => L.flatMap f` over list concatenation, the
empty list, and elementwise singletons.

## Main results

* `Cslib.ForMathlib.List.flatMap_iterate_append`: iterating `List.flatMap f` commutes with list
  concatenation.
* `Cslib.ForMathlib.List.flatMap_iterate_nil`: iterating `List.flatMap f` preserves the empty list.
* `Cslib.ForMathlib.List.flatMap_iterate_eq_flatMap`: iterating `List.flatMap f` distributes over
  elements.
-/

public section

namespace Cslib.ForMathlib.List

/-- Iterating `List.flatMap` commutes with list concatenation. -/
theorem flatMap_iterate_append {α : Type*} (f : α → List α) (k : ℕ) (l₁ l₂ : List α) :
    (fun L : List α => L.flatMap f)^[k] (l₁ ++ l₂) =
      ((fun L : List α => L.flatMap f)^[k] l₁) ++ ((fun L : List α => L.flatMap f)^[k] l₂) := by
  induction k generalizing l₁ l₂ with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply, List.flatMap_append]
    exact ih _ _

/-- Iterating `List.flatMap` on the empty list stays empty. -/
theorem flatMap_iterate_nil {α : Type*} (f : α → List α) (k : ℕ) :
    (fun L : List α => L.flatMap f)^[k] [] = [] := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Function.iterate_succ_apply, ih]

/-- Iterating `List.flatMap` distributes elementwise over a list `M`. -/
theorem flatMap_iterate_eq_flatMap {α : Type*} (f : α → List α) (k : ℕ) (M : List α) :
    (fun L => L.flatMap f)^[k] M = M.flatMap fun x => (fun L => L.flatMap f)^[k] [x] := by
  induction M with
  | nil => simp [flatMap_iterate_nil]
  | cons a rest ihM =>
    rw [List.flatMap_cons, ← ihM, ← flatMap_iterate_append, List.singleton_append]

end Cslib.ForMathlib.List
