/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn

/-!
# Tabulating `Fin.insertNth` and `Fin.removeNth` with `List.ofFn`

Expresses `List.ofFn (j.insertNth a f)` and `List.ofFn (j.removeNth x)` directly in terms of
`List.take` and `List.drop` on `List.ofFn`.

## Main results

* `Cslib.List.ofFn_insertNth`: inserting `a` at index `j` splits `List.ofFn f` at `j.val`.
* `Cslib.List.ofFn_removeNth`: removing index `j` drops entry `j.val` from `List.ofFn x`.
-/

public section

namespace Cslib.List

/-- Tabulating `j.insertNth a f` inserts `a` between the length-`j` prefix and suffix of
`List.ofFn f`. -/
theorem ofFn_insertNth {α : Type*} :
    ∀ {m : ℕ} (j : Fin (m + 1)) (a : α) (f : Fin m → α),
      List.ofFn (j.insertNth a f) = (List.ofFn f).take j.val ++ a :: (List.ofFn f).drop j.val
  | 0, j, a, f => by
    have hj : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.isLt)
    subst hj
    simp
  | m + 1, j, a, f => by
    refine Fin.cases ?_ (fun j' => ?_) j
    · simp [List.ofFn_succ]
    · conv_lhs => rw [← Fin.cons_self_tail f, Fin.insertNth_succ_cons]
      rw [List.ofFn_succ (f := Fin.cons _ _), List.ofFn_succ (f := f), Fin.cons_zero,
        Fin.val_succ, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
      simp only [Fin.cons_succ]
      exact congrArg (f 0 :: ·) (ofFn_insertNth j' a (Fin.tail f))

/-- Tabulating `j.removeNth x` removes entry `j.val` from `List.ofFn x`. -/
theorem ofFn_removeNth {α : Type*} :
    ∀ {m : ℕ} (j : Fin (m + 1)) (x : Fin (m + 1) → α),
      List.ofFn (j.removeNth x) = (List.ofFn x).take j.val ++ (List.ofFn x).drop (j.val + 1)
  | 0, j, x => by
    have hj : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.isLt)
    subst hj
    simp
  | m + 1, j, x => by
    refine Fin.cases ?_ (fun j' => ?_) j
    · simp only [Fin.val_zero, Nat.zero_add, List.take_zero, List.nil_append, List.ofFn_succ,
        List.drop_succ_cons, List.drop_zero]
      rfl
    · have h0 : j'.succ.removeNth x 0 = x 0 := by simp [Fin.removeNth]
      have hs : (fun i : Fin m => j'.succ.removeNth x i.succ) = j'.removeNth (x ∘ Fin.succ) := by
        ext i
        simp [Fin.removeNth]
      rw [List.ofFn_succ, h0, hs, ofFn_removeNth j' (x ∘ Fin.succ)]
      simp only [Fin.val_succ, List.ofFn_succ, List.take_succ_cons, List.drop_succ_cons,
        List.cons_append]
      rfl

end Cslib.List
