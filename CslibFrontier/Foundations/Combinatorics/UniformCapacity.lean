/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, Mathlib/Combinatorics/)

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Uniform finite allocations under individual capacities

There are `k` tasks, each requiring `q` distinct participants from a finite type `α`.
Participant `p` may participate in at most `cap p` tasks. Such an allocation exists exactly when
`k * q ≤ ∑ p, min k (cap p)`. Truncation at `k` records that one participant can contribute at
most once to each task.

This is an elementary uniform-demand instance of bounded bipartite degree realization. The
sufficiency proof inducts on the number of tasks: either `q` participants can serve every task,
or a task can include all participants whose capacities reach the current task count and be
filled with participants of positive capacity. Removing that task preserves the capacity bound.

## Main results

* `Cslib.ForMathlib.Finset.exists_card_eq_load_le_iff`: exact feasibility of a uniform finite
  allocation, with each participant's load expressed as a sum of membership indicators.
-/

public section

open Finset
open scoped BigOperators

namespace Cslib.ForMathlib.Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem exists_card_eq_load_le_of_mul_le_sum_min (cap : α → ℕ) (k q : ℕ)
    (h : k * q ≤ ∑ p, min k (cap p)) :
    ∃ Q : Fin k → Finset α, (∀ j, (Q j).card = q) ∧
      ∀ p, (∑ j, if p ∈ Q j then 1 else 0) ≤ cap p := by
  induction k generalizing cap with
  | zero =>
    exact ⟨Fin.elim0, fun j => Fin.elim0 j, by simp⟩
  | succ k ih =>
    let saturated : Finset α := univ.filter fun p => k + 1 ≤ cap p
    let positive : Finset α := univ.filter fun p => 0 < cap p
    by_cases hs : q ≤ saturated.card
    · obtain ⟨Q, hQ, hQc⟩ := exists_subset_card_eq hs
      refine ⟨fun _ => Q, fun _ => hQc, ?_⟩
      intro p
      by_cases hp : p ∈ Q
      · have hcap : k + 1 ≤ cap p := (mem_filter.mp (hQ hp)).2
        simpa [hp] using hcap
      · simp [hp]
    · have hpositive : q ≤ positive.card := by
        have hbound : (∑ p, min (k + 1) (cap p)) ≤ positive.card * (k + 1) := by
          calc
            (∑ p, min (k + 1) (cap p)) = ∑ p ∈ positive, min (k + 1) (cap p) := by
              symm
              apply sum_subset (subset_univ positive)
              intro p _ hp
              have hzero : cap p = 0 := by simpa [positive] using hp
              simp [hzero]
            _ ≤ ∑ _p ∈ positive, (k + 1) := sum_le_sum fun _ _ => min_le_left _ _
            _ = positive.card * (k + 1) := by simp
        apply Nat.le_of_mul_le_mul_left (c := k + 1)
        · simpa only [Nat.mul_comm] using h.trans hbound
        · omega
      have hsp : saturated ⊆ positive := by
        intro p hp
        have hcap := (mem_filter.mp hp).2
        exact mem_filter.mpr ⟨mem_univ _, by omega⟩
      obtain ⟨Q, hsQ, hQP, hQc⟩ :=
        exists_subsuperset_card_eq hsp (by omega) hpositive
      let nextCap : α → ℕ := fun p => if p ∈ Q then cap p - 1 else cap p
      have hpoint (p : α) : min (k + 1) (cap p) =
          min k (nextCap p) + (if p ∈ Q then 1 else 0) := by
        dsimp only [nextCap]
        by_cases hp : p ∈ Q
        · have hpos : 0 < cap p := (mem_filter.mp (hQP hp)).2
          simp only [hp, ↓reduceIte]
          omega
        · have hcap : cap p < k + 1 := by
            by_contra! hge
            exact hp (hsQ (mem_filter.mpr ⟨mem_univ _, hge⟩))
          simp only [hp, ↓reduceIte]
          omega
      have hsum : (∑ p, min k (nextCap p)) + q = ∑ p, min (k + 1) (cap p) := by
        calc
          (∑ p, min k (nextCap p)) + q =
              ∑ p, (min k (nextCap p) + (if p ∈ Q then 1 else 0)) := by
            rw [sum_add_distrib]
            simp [hQc]
          _ = ∑ p, min (k + 1) (cap p) := sum_congr rfl fun p _ => (hpoint p).symm
      have hnext : k * q ≤ ∑ p, min k (nextCap p) := by
        rw [Nat.succ_mul] at h
        omega
      obtain ⟨previous, hcard, hload⟩ := ih nextCap hnext
      refine ⟨Fin.cases Q previous, ?_, ?_⟩
      · intro j
        exact Fin.cases hQc hcard j
      · intro p
        rw [Fin.sum_univ_succ]
        simp only [Fin.cases_zero, Fin.cases_succ]
        change (if p ∈ Q then 1 else 0) +
          (∑ j : Fin k, if p ∈ previous j then 1 else 0) ≤ cap p
        have hprevious := hload p
        dsimp only [nextCap] at hprevious
        by_cases hp : p ∈ Q
        · have hpos : 0 < cap p := (mem_filter.mp (hQP hp)).2
          simp only [hp, ↓reduceIte] at hprevious ⊢
          omega
        · simpa only [hp, ↓reduceIte, Nat.zero_add] using hprevious

/-- There exist `k` sets of exactly `q` participants, with each participant `p` used at most
`cap p` times, if and only if the capacities truncated at `k` sum to at least `k * q`.
The statement includes zero tasks, zero demand, and an empty participant type. -/
theorem exists_card_eq_load_le_iff (cap : α → ℕ) (k q : ℕ) :
    (∃ Q : Fin k → Finset α, (∀ j, (Q j).card = q) ∧
      ∀ p, (∑ j, if p ∈ Q j then 1 else 0) ≤ cap p) ↔
      k * q ≤ ∑ p, min k (cap p) := by
  constructor
  · rintro ⟨Q, hcard, hload⟩
    calc
      k * q = ∑ j : Fin k, (Q j).card := by simp [hcard]
      _ = ∑ j : Fin k, ∑ p : α, if p ∈ Q j then 1 else 0 := by simp
      _ = ∑ p : α, ∑ j : Fin k, if p ∈ Q j then 1 else 0 := sum_comm
      _ ≤ ∑ p, min k (cap p) := by
        apply sum_le_sum
        intro p _
        refine le_min ?_ (hload p)
        simpa only [sum_boole, Nat.cast_id, Fintype.card_fin] using
          (univ.filter fun j : Fin k => p ∈ Q j).card_le_univ
  · exact exists_card_eq_load_le_of_mul_le_sum_min cap k q

end Cslib.ForMathlib.Finset
