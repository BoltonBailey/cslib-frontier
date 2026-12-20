/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.List.OfFn

/-!
# Prefix-appended `List.ofFn` arrays

Converts a piecewise index function on `Fin (pref.length + q)` reading `pref` on indices
`< pref.length` and `f` on the shifted suffix into `pref ++ List.ofFn f`
(`Cslib.ForMathlib.List.ofFn_prefix_append`).

## Main results

* `Cslib.ForMathlib.List.ofFn_prefix_append`: piecewise prefix-plus-suffix `List.ofFn` equals
  `pref ++ List.ofFn f`.
-/

public section

/-- Evaluating `List.ofFn` on a piecewise function returning `pref[k]` for `k < pref.length` and
`f ⟨k - pref.length, _⟩` otherwise yields `pref ++ List.ofFn f`. -/
theorem Cslib.ForMathlib.List.ofFn_prefix_append {α : Type*} (pref : List α) {q : ℕ}
    (f : Fin q → α) :
    (List.ofFn fun k : Fin (pref.length + q) =>
      if hk : k.val < pref.length then pref[k.val]
      else f ⟨k.val - pref.length, by omega⟩) = pref ++ List.ofFn f := by
  refine List.ext_getElem (by simp only [List.length_ofFn, List.length_append]) fun k hk₁ _ => ?_
  simp only [List.getElem_ofFn]
  by_cases hk : k < pref.length
  · simp only [hk, ↓reduceDIte, List.getElem_append_left hk]
  · simp only [hk, ↓reduceDIte, List.getElem_append_right (Nat.le_of_not_lt hk), List.getElem_ofFn]
