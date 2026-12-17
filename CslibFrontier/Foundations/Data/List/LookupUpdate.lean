/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Logic.Function.Basic
import CslibFrontier.Foundations.Data.List.Lookup

/-!
# Function.update bridges for list lookup and containment

## Main results

* `Cslib.ForMathlib.List.lookup_cons_eq_functionUpdate`: extending an association list updates
  `List.lookup` via `Function.update`.
* `Cslib.ForMathlib.List.contains_cons_eq_functionUpdate`: extending a list updates
  `List.contains` via `Function.update`.
-/

public section

/-- Looking up in an association list extended by an entry equals a `Function.update`. -/
theorem Cslib.ForMathlib.List.lookup_cons_eq_functionUpdate {α β : Type*} [BEq α] [LawfulBEq α]
    [DecidableEq α] (k : α) (b : β) (l : List (α × β)) :
    (fun x => ((k, b) :: l).lookup x) = Function.update (fun x => l.lookup x) k (some b) := by
  funext x
  simp [List.lookup_cons_eq_ite, Function.update]

/-- Containment in a list extended by an entry equals a `Function.update` to `true`. -/
theorem Cslib.ForMathlib.List.contains_cons_eq_functionUpdate {α : Type*} [BEq α] [LawfulBEq α]
    [DecidableEq α] (k : α) (l : List α) :
    (fun x => (k :: l).contains x) = Function.update (fun x => l.contains x) k true := by
  funext x
  by_cases h : x = k <;> simp [Function.update, h]
