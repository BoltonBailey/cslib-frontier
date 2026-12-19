/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
import CslibFrontier.Foundations.Data.List.RowMajor
import Mathlib.Data.List.GetD

/-!
# Flat indexing into `List.finRange`-flattened square tables

## Main results

* `Cslib.ForMathlib.List.drop_finRange_eq_cons`: splitting off the head element `⟨k, hk⟩` from
  `(List.finRange n).drop k`.
* `List.length_flatMap_finRange`: length `m * n` of an `m × n` table flattened via
  `(List.finRange m).flatMap fun a => (List.finRange n).map (f a)`.
* `List.getElem_flatMap_finRange`: read cell `(u, v)` from an `n × n` table flattened via
  `(List.finRange n).flatMap fun a => (List.finRange n).map (f a)`.
-/

public section

namespace List

/-- Length of an `m × n` row-major table flattened via `List.finRange`. -/
theorem length_flatMap_finRange {α : Type*} {m n : ℕ} (f : Fin m → Fin n → α) :
    ((finRange m).flatMap fun a => (finRange n).map (f a)).length = m * n := by
  simpa only [ofFn_eq_map, length_map, length_finRange] using congrArg length (flatMap_ofFn_prod f)

/-- Exact indexing into a row-major flattened `n × n` table via `List.finRange`. -/
theorem getElem_flatMap_finRange {α : Type*} {n : ℕ} (f : Fin n → Fin n → α) (u v : Fin n)
    (h : u.val * n + v.val <
      ((finRange n).flatMap fun a => (finRange n).map (f a)).length) :
    ((finRange n).flatMap fun a => (finRange n).map (f a))[u.val * n + v.val]'h = f u v := by
  have hget := getD_flatMap_ofFn f (f u v) u v
  simp only [ofFn_eq_map, getD_eq_getElem?_getD, getElem?_eq_getElem h, Option.getD_some] at hget
  exact hget

end List

namespace Cslib.ForMathlib.List

/-- Dropping `k < n` elements from `List.finRange n` splits off `⟨k, hk⟩` at the head. -/
theorem drop_finRange_eq_cons {n k : ℕ} (hk : k < n) :
    (List.finRange n).drop k = ⟨k, hk⟩ :: (List.finRange n).drop (k + 1) := by
  rw [List.drop_eq_getElem_cons (by simp [hk]), List.getElem_finRange]
  simp

end Cslib.ForMathlib.List
