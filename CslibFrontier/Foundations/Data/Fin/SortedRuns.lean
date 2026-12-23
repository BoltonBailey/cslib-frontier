/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Order.SuccPred.Fin

/-!
# Run heads of a sorted key array

The first slot of a run can be detected using only its predecessor.
When the keys are monotone, the run heads have distinct keys and each
key present in the array has a head at or before every occurrence.

## Main results

`exists_head` and `head_unique` give one run head for each key in a monotone array.
-/

public section

namespace Cslib.ForMathlib.Fin.SortedRuns

variable {k : ℕ} {α : Type*}

/-- The first slot of any consecutive sequence of equal keys. -/
@[expose] def IsHead (key : Fin k → α) (i : Fin k) : Prop :=
  i.val = 0 ∨ key (Order.pred i) ≠ key i

instance [DecidableEq α] (key : Fin k → α) (i : Fin k) : Decidable (IsHead key i) :=
  inferInstanceAs (Decidable (_ = 0 ∨ _ ≠ _))

/-- Follow equal predecessors back to the head of the current run. -/
theorem exists_head (key : Fin k → α) (i : Fin k) :
    ∃ j ≤ i, IsHead key j ∧ key j = key i := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    induction i using Fin.induction with
    | zero => exact ⟨0, le_rfl, .inl rfl, rfl⟩
    | succ i ih =>
      by_cases same : key i.castSucc = key i.succ
      · obtain ⟨j, le, head, eq⟩ := ih
        exact ⟨j, le.trans (Fin.castSucc_le_succ i), head, eq.trans same⟩
      · exact ⟨_, le_rfl, .inr same, rfl⟩

private theorem not_head_of_earlier [PartialOrder α] {key : Fin k → α} (sorted : Monotone key)
    {i j : Fin k} (lt : i < j) (eq : key i = key j) : ¬ IsHead key j := by
  rintro (zero | different)
  · exact (Nat.ne_of_gt (Nat.zero_le i.val |>.trans_lt lt)) zero
  · exact different ((sorted.eq_of_ge_of_le eq (Order.le_pred_of_lt lt)
      (Order.pred_le j)).trans eq)

/-- Two run heads of a monotone array have the same key only when they coincide. -/
theorem head_unique [PartialOrder α] {key : Fin k → α} (sorted : Monotone key)
    {i j : Fin k} (hi : IsHead key i) (hj : IsHead key j) (eq : key i = key j) : i = j := by
  rcases lt_trichotomy i j with lt | equal | gt
  · exact (not_head_of_earlier sorted lt eq hj).elim
  · exact equal
  · exact (not_head_of_earlier sorted gt eq.symm hi).elim

end Cslib.ForMathlib.Fin.SortedRuns
