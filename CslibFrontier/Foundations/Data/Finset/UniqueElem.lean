/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card

/-!
# Unique-element extraction from a finite set

Computable singleton extraction `Cslib.ForMathlib.Finset.uniqueElem?`, returning `some x` when a
finite set is the singleton `{x}` and `none` otherwise.
-/

public section

namespace Cslib.ForMathlib.Finset

open _root_.Finset

/-- Computable singleton extraction: returns `some x` if `s = {x}` (i.e. `s.card = 1`) and `none`
otherwise. -/
@[expose] def uniqueElem? {α : Type*} (s : Finset α) : Option α :=
  if h : s.card = 1 then
    some (s.choose (fun _ => True) (by
      obtain ⟨x, hx⟩ := card_eq_one.mp h
      exact ⟨x, ⟨hx ▸ mem_singleton_self x, trivial⟩,
        fun y hy => mem_singleton.mp (hx ▸ hy.1)⟩))
  else
    none

/-- `uniqueElem? s = some x` if and only if `s` is the singleton `{x}`. -/
@[simp]
theorem uniqueElem?_eq_some_iff {α : Type*} {s : Finset α} {x : α} :
    uniqueElem? s = some x ↔ s = {x} := by
  unfold uniqueElem?
  split_ifs with h
  · obtain ⟨y, hy⟩ := card_eq_one.mp h
    generalize_proofs hp
    have hchoose : s.choose (fun _ => True) hp = y :=
      mem_singleton.mp (hy ▸ (choose_spec (fun _ => True) s hp).1)
    rw [hchoose, Option.some.injEq, hy, singleton_inj, eq_comm]
  · simp only [false_iff]
    rintro rfl
    exact h (card_singleton x)

/-- Extracting the unique element of `{x}` returns `some x`. -/
@[simp]
theorem uniqueElem?_singleton {α : Type*} (x : α) :
    uniqueElem? ({x} : Finset α) = some x :=
  uniqueElem?_eq_some_iff.mpr rfl

end Cslib.ForMathlib.Finset
