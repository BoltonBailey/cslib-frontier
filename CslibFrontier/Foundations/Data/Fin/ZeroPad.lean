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

Defines `Cslib.ForMathlib.Fin.zeroPadNat` and `Cslib.ForMathlib.Fin.zeroPad`, extending
`v : Fin n → α` to `ℕ → α` or `Fin N → α` by padding indices `i ≥ n` with `0`, together with
their evaluation equations.

## Main definitions

* `Cslib.ForMathlib.Fin.zeroPadNat`: zero-extension of `v : Fin n → α` to `ℕ → α`.
* `Cslib.ForMathlib.Fin.zeroPad`: zero-extension of `v : Fin n → α` to length `N`.

## Main results

* `Cslib.ForMathlib.Fin.zeroPadNat_of_lt`: evaluation of `zeroPadNat` on indices below `n`.
* `Cslib.ForMathlib.Fin.zeroPadNat_of_not_lt`: evaluation of `zeroPadNat` on indices at or
  above `n`.
* `Cslib.ForMathlib.Fin.zeroPad_of_lt`: evaluation of `zeroPad` on indices below `n`.
* `Cslib.ForMathlib.Fin.zeroPad_of_not_lt`: evaluation of `zeroPad` on indices at or above `n`.
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.ForMathlib.Fin

/-- Zero-extend a finite vector `v : Fin n → α` to `ℕ → α`, padding indices `i ≥ n` with `0`. -/
@[expose] def zeroPadNat {α : Type*} [Zero α] {n : ℕ} (v : Fin n → α) (i : ℕ) : α :=
  if h : i < n then v ⟨i, h⟩ else 0

/-- Evaluating `zeroPadNat` on an index below `n` recovers the original entry. -/
@[simp]
theorem zeroPadNat_of_lt {α : Type*} [Zero α] {n : ℕ} (v : Fin n → α) {i : ℕ}
    (h : i < n) : zeroPadNat v i = v ⟨i, h⟩ := by
  simp only [zeroPadNat, h, ↓reduceDIte]

/-- Evaluating `zeroPadNat` on an index at or above `n` gives `0`. -/
@[simp]
theorem zeroPadNat_of_not_lt {α : Type*} [Zero α] {n : ℕ} (v : Fin n → α) {i : ℕ}
    (h : ¬ i < n) : zeroPadNat v i = 0 := by
  simp only [zeroPadNat, h, ↓reduceDIte]

/-- Zero-extend a finite vector `v : Fin n → α` to length `N`. -/
@[expose] def zeroPad {α : Type*} [Zero α] {n : ℕ} (N : ℕ) (v : Fin n → α) (i : Fin N) : α :=
  zeroPadNat v i.val

/-- Evaluating `zeroPad` on an index below `n` recovers the original entry. -/
@[simp, scoped grind =]
theorem zeroPad_of_lt {α : Type*} [Zero α] {n N : ℕ} (v : Fin n → α) {i : Fin N}
    (h : i.val < n) : zeroPad N v i = v ⟨i.val, h⟩ :=
  zeroPadNat_of_lt v h

/-- Evaluating `zeroPad` on an index at or above `n` gives `0`. -/
@[simp, scoped grind =]
theorem zeroPad_of_not_lt {α : Type*} [Zero α] {n N : ℕ} (v : Fin n → α) {i : Fin N}
    (h : ¬ i.val < n) : zeroPad N v i = 0 :=
  zeroPadNat_of_not_lt v h

end Cslib.ForMathlib.Fin
