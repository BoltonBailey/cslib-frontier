/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# Uniqueness of right-fold list recursions

Any function `g : List α → β` characterized by a base value `g [] = init` and a structural step
`g (a :: l) = step a (g l)` equals `l.foldr step init` (`foldr_eq_of_rec`). Specializing via
`List.map_eq_foldr`, `List.foldr_map`, and the defining equations of `List.all` and `List.flatMap`
identifies auxiliary nested-inductive list recursors with standard list combinators in one line.

## Main results

* `Cslib.ForMathlib.List.foldr_eq_of_rec`: uniqueness of structural right-fold list recursion.
* `Cslib.ForMathlib.List.all_eq_of_rec`: identification with `List.all`.
* `Cslib.ForMathlib.List.map_eq_of_rec`: identification with `List.map`.
* `Cslib.ForMathlib.List.flatMap_eq_of_rec`: identification with `List.flatMap`.
* `Cslib.ForMathlib.List.foldr_map_eq_of_rec`: identification with `(·.map f).foldr op init`.
-/

public section

namespace Cslib.ForMathlib.List

/-- Uniqueness of right-fold recursion on lists: a function `g : List α → β` with `g [] = init`
and `g (a :: l) = step a (g l)` agrees with `l.foldr step init`. -/
theorem foldr_eq_of_rec {α β : Type*} (g : List α → β) {step : α → β → β} {init : β}
    (hnil : g [] = init) (hcons : ∀ a l, g (a :: l) = step a (g l)) :
    ∀ l, g l = l.foldr step init
  | [] => hnil
  | a :: l => (hcons a l).trans (congrArg (step a) (foldr_eq_of_rec g hnil hcons l))

/-- A list recursion with base `true` and step `p a && ·` agrees with `List.all p`. -/
theorem all_eq_of_rec {α : Type*} (g : List α → Bool) {p : α → Bool}
    (hnil : g [] = true) (hcons : ∀ a l, g (a :: l) = (p a && g l)) (l : List α) :
    g l = l.all p :=
  (foldr_eq_of_rec g hnil hcons l).trans
    (foldr_eq_of_rec (List.all · p) rfl (fun _ _ => List.all_cons) l).symm

/-- A list recursion with base `[]` and step `f a :: ·` agrees with `List.map f`. -/
theorem map_eq_of_rec {α β : Type*} (g : List α → List β) {f : α → β}
    (hnil : g [] = []) (hcons : ∀ a l, g (a :: l) = f a :: g l) (l : List α) :
    g l = l.map f :=
  (foldr_eq_of_rec g hnil hcons l).trans List.map_eq_foldr.symm

/-- A list recursion with base `[]` and step `f a ++ ·` agrees with `List.flatMap f`. -/
theorem flatMap_eq_of_rec {α β : Type*} (g : List α → List β) {f : α → List β}
    (hnil : g [] = []) (hcons : ∀ a l, g (a :: l) = f a ++ g l) (l : List α) :
    g l = l.flatMap f :=
  (foldr_eq_of_rec g hnil hcons l).trans
    (foldr_eq_of_rec (List.flatMap f) rfl (fun _ _ => List.flatMap_cons) l).symm

/-- A list recursion with base `init` and step `op (f a)` agrees with `(·.map f).foldr op init`. -/
theorem foldr_map_eq_of_rec {α β γ : Type*} (g : List α → γ) {op : β → γ → γ} {f : α → β}
    {init : γ} (hnil : g [] = init) (hcons : ∀ a l, g (a :: l) = op (f a) (g l)) (l : List α) :
    g l = (l.map f).foldr op init :=
  (foldr_eq_of_rec g hnil hcons l).trans (List.foldr_map (f := f) (g := op)).symm

end Cslib.ForMathlib.List
