/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# Last matching index in a list

`Cslib.ForMathlib.List.findLastMatchIdx?` returns the greatest index `i < xs.length` at which a
Boolean predicate `p` holds, computed by a single left-to-right `List.foldl` that overwrites the
recorded index on every match without early exit (no running-time or side-channel claim is made).

## Main definitions

* `Cslib.ForMathlib.List.findLastMatchIdx?`: last index in a list satisfying a Boolean predicate.

## Main results

* `Cslib.ForMathlib.List.findLastMatchIdx?_eq_some_iff`: `findLastMatchIdx? p xs = some i` iff
  `i < xs.length`, `p xs[i] = true`, and no strictly later index satisfies `p`.
* `Cslib.ForMathlib.List.findLastMatchIdx?_eq_none_iff`: `findLastMatchIdx? p xs = none` iff `p`
  is `false` on every element of `xs`.
-/

public section

namespace Cslib.ForMathlib.List

open _root_.List

variable {α : Type*}

/-- Return the last index `i < xs.length` where `p xs[i] = true`, scanning left to right with
`List.foldl` and overwriting the recorded index on every match. -/
@[expose] def findLastMatchIdx? (p : α → Bool) (xs : List α) : Option ℕ :=
  (xs.foldl (fun (acc : ℕ × Option ℕ) x =>
    (acc.1 + 1, if p x then some acc.1 else acc.2)) (0, none)).2

/-- `findLastMatchIdx?` returns `none` on the empty list. -/
@[simp, scoped grind =] theorem findLastMatchIdx?_nil (p : α → Bool) :
    findLastMatchIdx? p [] = none := rfl

private lemma foldl_findLastMatchIdx?_fst (p : α → Bool) (xs : List α) (k : ℕ)
    (cur : Option ℕ) :
    (xs.foldl (fun (acc : ℕ × Option ℕ) x =>
      (acc.1 + 1, if p x then some acc.1 else acc.2)) (k, cur)).1 = k + xs.length := by
  induction xs generalizing k cur with
  | nil => simp
  | cons x xs ih =>
    simp only [foldl_cons, ih, length_cons]
    omega

/-- Appending one element updates `findLastMatchIdx?` to the new index when `p x` holds, and leaves
it unchanged otherwise. -/
@[simp, scoped grind =] theorem findLastMatchIdx?_append_singleton (p : α → Bool) (xs : List α)
    (x : α) :
    findLastMatchIdx? p (xs ++ [x]) = if p x then some xs.length else findLastMatchIdx? p xs := by
  simp only [findLastMatchIdx?, foldl_append, foldl_cons, foldl_nil, foldl_findLastMatchIdx?_fst,
    Nat.zero_add]

/-- `findLastMatchIdx? p xs = some i` iff `i` is in bounds, satisfies `p`, and no strictly later
index in `xs` satisfies `p`. -/
theorem findLastMatchIdx?_eq_some_iff {p : α → Bool} {xs : List α} {i : ℕ} :
    findLastMatchIdx? p xs = some i ↔
      ∃ hi : i < xs.length, p xs[i] = true ∧
        ∀ (j : ℕ) (hj : j < xs.length), i < j → p xs[j] = false := by
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton xs x ih =>
    rw [findLastMatchIdx?_append_singleton]
    cases hpx : p x with
    | true =>
      simp only [↓reduceIte, Option.some.injEq, length_append, length_singleton]
      constructor
      · rintro rfl
        exact ⟨Nat.lt_succ_self _, by simp [hpx], fun _ _ _ => by omega⟩
      · rintro ⟨hi, _, hlast⟩
        by_contra hne
        have hf := hlast xs.length (Nat.lt_succ_self _) (by omega)
        simp [hpx] at hf
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ih, length_append, length_singleton]
      constructor
      · rintro ⟨hi, hpi, hlast⟩
        refine ⟨by omega, by simpa [getElem_append_left hi] using hpi, fun j hj hlt => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
        · simpa [getElem_append_left hj'] using hlast j hj' hlt
        · simp [hpx]
      · rintro ⟨hi, hpi, hlast⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
        · refine ⟨hi', by simpa [getElem_append_left hi'] using hpi, fun j hj hlt => ?_⟩
          simpa [getElem_append_left hj] using hlast j (by omega) hlt
        · simp [hpx] at hpi

/-- `findLastMatchIdx? p xs = none` iff `p` returns `false` on every element of `xs`. -/
theorem findLastMatchIdx?_eq_none_iff {p : α → Bool} {xs : List α} :
    findLastMatchIdx? p xs = none ↔ ∀ x ∈ xs, p x = false := by
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton xs x ih =>
    rw [findLastMatchIdx?_append_singleton]
    cases hpx : p x <;> simp [ih, hpx, or_imp, forall_and]

/-- If some element of `xs` satisfies `p`, then `findLastMatchIdx? p xs` returns `some i` for some
index `i`. -/
theorem exists_findLastMatchIdx?_eq_some_of_mem {p : α → Bool} {xs : List α} {x : α}
    (hx : x ∈ xs) (hp : p x = true) :
    ∃ i, findLastMatchIdx? p xs = some i := by
  cases h : findLastMatchIdx? p xs with
  | some i => exact ⟨i, rfl⟩
  | none =>
    have hf := findLastMatchIdx?_eq_none_iff.mp h x hx
    simp [hp] at hf

private example :
    findLastMatchIdx? (fun b : Bool => b) [true, false, true, false] = some 2 ∧
    findLastMatchIdx? (fun b : Bool => b) [false, false] = none :=
  ⟨rfl, rfl⟩

end Cslib.ForMathlib.List
