/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# Last occurrences before a list index

`Cslib.ForMathlib.List.lastOcc` looks for a natural-number label before a given index, reading a
missing list entry as zero. Its laws describe the successful index and the absence of a match.

## Main results

* `Cslib.ForMathlib.List.lastOcc_eq_some`, `Cslib.ForMathlib.List.lastOcc_eq_some_of`: the index
  of the last matching entry.
* `Cslib.ForMathlib.List.lastOcc_eq_none`: every earlier position has a different label.
-/

public section

namespace Cslib.ForMathlib.List

/-- The last index before `p` at which `qs` reads `j`, taking missing entries to be zero. -/
@[expose] def lastOcc (qs : List ℕ) (j p : ℕ) : Option ℕ :=
  (List.range p).reverse.find? fun w => decide (qs.getD w 0 = j)

/-- A zero bound leaves no earlier position to search. -/
theorem lastOcc_zero (qs : List ℕ) (j : ℕ) : lastOcc qs j 0 = none := rfl

/-- Enlarging the bound by one checks the newly included position first. -/
theorem lastOcc_succ (qs : List ℕ) (j p : ℕ) :
    lastOcc qs j (p + 1) = if qs.getD p 0 = j then some p else lastOcc qs j p := by
  unfold lastOcc
  rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.find?_cons]
  by_cases h : qs.getD p 0 = j <;> simp only [h, decide_true, decide_false, ↓reduceIte]

/-- The last occurrence is a matching index, with no later match below the bound. -/
theorem lastOcc_eq_some {qs : List ℕ} {j p w : ℕ} (h : lastOcc qs j p = some w) :
    w < p ∧ qs.getD w 0 = j ∧ ∀ w', w < w' → w' < p → qs.getD w' 0 ≠ j := by
  induction p with
  | zero => simp [lastOcc_zero] at h
  | succ p ih =>
    rw [lastOcc_succ] at h
    split_ifs at h with hp
    · exact Option.some.inj h ▸ ⟨Nat.lt_succ_self _, hp, fun _ _ _ => by omega⟩
    · obtain ⟨h1, h2, h3⟩ := ih h
      refine ⟨by omega, h2, fun w' hw1 hw2 => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hw2 with hw | rfl
      · exact h3 w' hw1 hw
      · exact hp

/-- There is no occurrence exactly when no index below the bound matches. -/
theorem lastOcc_eq_none {qs : List ℕ} {j p : ℕ} :
    lastOcc qs j p = none ↔ ∀ w < p, qs.getD w 0 ≠ j := by
  unfold lastOcc
  simp [List.find?_eq_none]

/-- A matching index with no later match below the bound is the last occurrence. -/
theorem lastOcc_eq_some_of {qs : List ℕ} {j p w : ℕ} (hw : w < p) (hwj : qs.getD w 0 = j)
    (hnext : ∀ w', w < w' → w' < p → qs.getD w' 0 ≠ j) : lastOcc qs j p = some w := by
  induction p with
  | zero => omega
  | succ p ih =>
    rw [lastOcc_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hw with hw' | rfl
    · rw [ite_eq_right (hnext p hw' (by omega))]
      exact ih hw' fun w' h1 h2 => hnext w' h1 (by omega)
    · rw [ite_eq_left hwj]

end Cslib.ForMathlib.List
