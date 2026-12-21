/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.List.NodupFlatMap
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Ring

/-!
# Short lists over a list

`Cslib.ForMathlib.List.listsUpTo l r` lists the lists of length at most `r` whose entries come from
`l` (`Cslib.ForMathlib.List.mem_listsUpTo`). There are at most `(l.length + 1) ^ r` of them
(`Cslib.ForMathlib.List.length_listsUpTo_le`), and fewer than `l.length ^ (r + 1)` when
`2 ≤ l.length` (`Cslib.ForMathlib.List.length_listsUpTo_lt_pow`), so for a fixed `r` the listing
has polynomial length.

## Main definitions

* `Cslib.ForMathlib.List.listsUpTo`: the lists of length at most `r` with entries from `l`.

## Main results

* `Cslib.ForMathlib.List.mem_listsUpTo`: membership in `Cslib.ForMathlib.List.listsUpTo l r`.
* `Cslib.ForMathlib.List.length_listsUpTo_le`: there are at most `(l.length + 1) ^ r` such lists.
* `Cslib.ForMathlib.List.length_listsUpTo_lt_pow`: fewer than `l.length ^ (r + 1)` such lists when
  `2 ≤ l.length`.
* `Cslib.ForMathlib.List.nodup_listsUpTo`: over a list without duplicates, the listing has no
  duplicates.
-/

@[expose] public section

namespace Cslib.ForMathlib.List

open _root_.List

variable {α : Type*}

/-- The lists of length at most `r` with entries from `l`: the empty list, then each entry of `l`
followed by each list of length at most `r - 1`. -/
def listsUpTo (l : List α) : ℕ → List (List α)
  | 0 => [[]]
  | r + 1 => [] :: l.flatMap fun a => (listsUpTo l r).map (a :: ·)

/-- A list is in `listsUpTo l r` exactly when it has length at most `r` and entries from `l`. -/
theorem mem_listsUpTo {l : List α} {r : ℕ} {P : List α} :
    P ∈ listsUpTo l r ↔ P.length ≤ r ∧ ∀ a ∈ P, a ∈ l := by
  induction r generalizing P with
  | zero => cases P <;> simp [listsUpTo]
  | succ r ih =>
    cases P with
    | nil => simp [listsUpTo]
    | cons a P =>
      simp only [listsUpTo, mem_cons, reduceCtorEq, false_or, mem_flatMap, mem_map,
        cons.injEq, length_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨b, hb, Q, hQ, rfl, rfl⟩
        have := ih.1 hQ
        exact ⟨by omega, hb, this.2⟩
      · rintro ⟨hlen, ha, hP⟩
        exact ⟨a, ha, P, ih.2 ⟨by omega, hP⟩, rfl, rfl⟩

/-- There are at most `(l.length + 1) ^ r` lists of length at most `r` with entries from `l`. -/
theorem length_listsUpTo_le (l : List α) (r : ℕ) :
    (listsUpTo l r).length ≤ (l.length + 1) ^ r := by
  induction r with
  | zero => simp [listsUpTo]
  | succ r ih =>
    rw [listsUpTo, length_cons,
      length_flatMap_of_forall_length_eq (fun _ _ => length_map _)]
    calc l.length * (listsUpTo l r).length + 1
        ≤ l.length * (l.length + 1) ^ r + (l.length + 1) ^ r := by
          gcongr
          exact Nat.one_le_pow _ _ (by omega)
      _ = (l.length + 1) ^ (r + 1) := by ring

/-- With at least two entries to choose from, there are fewer than `l.length ^ (r + 1)` lists of
length at most `r` (`Cslib.ForMathlib.List.length_listsUpTo_le` gives `(l.length + 1) ^ r` for
every `l`). -/
theorem length_listsUpTo_lt_pow {l : List α} (hl : 2 ≤ l.length) (r : ℕ) :
    (listsUpTo l r).length < l.length ^ (r + 1) := by
  induction r with
  | zero => simp only [listsUpTo, length_singleton, zero_add, pow_one]; omega
  | succ r ih =>
    rw [listsUpTo, length_cons,
      length_flatMap_of_forall_length_eq (fun _ _ => length_map _)]
    calc l.length * (listsUpTo l r).length + 1
        < l.length * ((listsUpTo l r).length + 1) := by rw [Nat.mul_add]; omega
      _ ≤ l.length * l.length ^ (r + 1) := Nat.mul_le_mul_left _ ih
      _ = l.length ^ (r + 1 + 1) := by ring

/-- Over a list without duplicates, the short lists have no duplicates. -/
theorem nodup_listsUpTo {l : List α} (hl : l.Nodup) (r : ℕ) : (listsUpTo l r).Nodup := by
  induction r with
  | zero => simp [listsUpTo]
  | succ r ih =>
    rw [listsUpTo, nodup_cons]
    exact ⟨by simp, nodup_flatMap_map hl (fun _ => ih)
      (f := List.cons) fun _ _ _ _ h => List.cons.inj h⟩

end Cslib.ForMathlib.List
