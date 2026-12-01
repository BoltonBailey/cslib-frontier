/-
Copyright (c) 2026 Paulo Matos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paulo Matos
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.List.InsertIdx

/-!
# Insertion by index through `take` and `drop`

## Main results

* `List.insertIdx_eq_take_append_cons_drop`: inserting at an index at most the length puts the
  new element between `take` and `drop` at that index. It is the insertion counterpart of core's
  `List.set_eq_take_append_cons_drop`.
-/

public section

/-- Inserting at an index at most the length puts the new element between `take` and `drop` at
that index. -/
theorem List.insertIdx_eq_take_append_cons_drop {α : Type*} {l : List α} {i : ℕ} (x : α)
    (h : i ≤ l.length) : l.insertIdx i x = l.take i ++ x :: l.drop i := by
  induction l generalizing i with
  | nil => simp_all
  | cons a l ih =>
    cases i with
    | zero => simp
    | succ i => simp [List.insertIdx_succ_cons, ih (by simpa using h)]
