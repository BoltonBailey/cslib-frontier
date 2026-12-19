/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# Zero-Extension Padding for `Fin`-Indexed Functions

Defines `Cslib.ForMathlib.Fin.zeroPad`, extending `v : Fin n → α` to `Fin N → α` by padding
indices `i ≥ n` with `0`, together with its `@[simp, scoped grind =]` evaluation equations.

## Main definitions

* `Cslib.ForMathlib.Fin.zeroPad`: zero-extension of `v : Fin n → α` to length `N`.

## Main results

* `Cslib.ForMathlib.Fin.zeroPad_of_lt`: evaluation on indices below `n`.
* `Cslib.ForMathlib.Fin.zeroPad_of_not_lt`: evaluation on indices at or above `n`.
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.ForMathlib.Fin

/-- Zero-extend a finite vector `v : Fin n → α` to length `N`. -/
@[expose] def zeroPad {α : Type*} [Zero α] {n : ℕ} (N : ℕ) (v : Fin n → α) (i : Fin N) : α :=
  if h : i.val < n then v ⟨i.val, h⟩ else 0

/-- Evaluating `zeroPad` on an index below `n` recovers the original entry. -/
@[simp, scoped grind =]
theorem zeroPad_of_lt {α : Type*} [Zero α] {n N : ℕ} (v : Fin n → α) {i : Fin N}
    (h : i.val < n) : zeroPad N v i = v ⟨i.val, h⟩ := by
  simp only [zeroPad, h, ↓reduceDIte]

/-- Evaluating `zeroPad` on an index at or above `n` gives `0`. -/
@[simp, scoped grind =]
theorem zeroPad_of_not_lt {α : Type*} [Zero α] {n N : ℕ} (v : Fin n → α) {i : Fin N}
    (h : ¬ i.val < n) : zeroPad N v i = 0 := by
  simp only [zeroPad, h, ↓reduceDIte]

end Cslib.ForMathlib.Fin
