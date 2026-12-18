/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate (Mathlib, `Data/List/OfFn`)

public import CslibFrontier.Init
public import Mathlib.Data.List.OfFn

/-!
# Zipping tabulated `List.ofFn` arrays

`Cslib.ForMathlib.List.zip_ofFn` identifies `(List.ofFn f).zip (List.ofFn g)` with
`List.ofFn fun i => (f i, g i)`.

## Main results

* `Cslib.ForMathlib.List.zip_ofFn`: zipping two `List.ofFn` lists over the same `Fin n` equals
  tabulating the paired values.
-/

public section

namespace Cslib.ForMathlib.List

/-- Zipping two `List.ofFn` lists over `Fin n` yields the `List.ofFn` of their pointwise pairs. -/
theorem zip_ofFn {α β : Type*} {n : ℕ} (f : Fin n → α) (g : Fin n → β) :
    (List.ofFn f).zip (List.ofFn g) = List.ofFn fun i => (f i, g i) := by
  apply List.ext_getElem (by simp only [List.length_zip, List.length_ofFn, min_self])
  intro i hi _
  simp only [List.length_zip, List.length_ofFn, min_self] at hi
  simp only [List.getElem_zip, List.getElem_ofFn]

end Cslib.ForMathlib.List
