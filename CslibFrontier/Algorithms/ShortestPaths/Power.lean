/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ShortestPaths.Walk
import Mathlib.Data.Fintype.BigOperators

/-!
# Shortest distances as (min,+) matrix powers

Specializes the generic matrix-power walk-sum theorems of
`CslibFrontier.Algorithms.ShortestPaths.Semiring` to `MinTropical R`: `(W ^ m) i j` is the least
weight of a walk from `i` to `j` with exactly `m` edges, `((1 + W) ^ k) i j` is the least weight
of a walk with at most `k` edges, and without negative cycles `(1 + W) ^ k = withOneDiag W ^ k`
is the shortest-distance matrix for every `k ≥ card V - 1`. The same powers decide `NoNegCycle`.

## Main results

* `Cslib.Algorithms.ShortestPaths.one_add_eq_withOneDiag`: without negative cycles,
  `1 + W = withOneDiag W`.
* `Cslib.Algorithms.ShortestPaths.pow_apply_le_walkWeight`,
  `Cslib.Algorithms.ShortestPaths.exists_walk_of_pow`: `(W ^ m) i j` is the least weight of a
  walk from `i` to `j` with `m` edges.
* `Cslib.Algorithms.ShortestPaths.one_add_pow_apply_le`,
  `Cslib.Algorithms.ShortestPaths.exists_walk_of_one_add_pow`: the same for `(1 + W) ^ k` and
  walks with at most `k` edges.
* `Cslib.Algorithms.ShortestPaths.isShortestDistances_one_add_pow`: without negative cycles,
  `(1 + W) ^ k` is the shortest-distance matrix for every `k ≥ card V - 1`.
* `Cslib.Algorithms.ShortestPaths.isShortestDistances_withOneDiag_pow`: the same for
  `withOneDiag W`.
* `Cslib.Algorithms.ShortestPaths.noNegCycle_iff_one_le_one_add_pow_diag`: negative-cycle
  detection, and a `DecidablePred NoNegCycle` instance.

## References

* [Cormen, Leiserson, Rivest and Stein, *Introduction to Algorithms*][CLRS2009], Section 25.1.
-/

public section

open MinTropical
open Cslib.ForMathlib.MinTropical (add_le_right exists_sum_eq sum_le_of_mem)

namespace Cslib.Algorithms.ShortestPaths

variable {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {V : Type*}

/-- Without negative cycles, adding the tropical identity replaces the diagonal by `1`. -/
theorem one_add_eq_withOneDiag [DecidableEq V] {W : Matrix V V (MinTropical R)}
    (hW : NoNegCycle W) : 1 + W = withOneDiag W :=
  one_add_eq_withOneDiag_of_cycleAbsorbed (cycleAbsorbed_iff_noNegCycle.mpr hW)

variable [Fintype V] [DecidableEq V]

/-- `(W ^ m) i j` is at most the weight of every walk from `i` to `j` with `m` edges. -/
theorem pow_apply_le_walkWeight (W : Matrix V V (MinTropical R)) (i : V) (l : List V) :
    (W ^ l.length) i (l.getLastD i) ≤ walkWeight W i l := by
  rw [pow_apply_eq_sum_walksOfLen]
  exact sum_le_of_mem _ (mem_walksOfLen.mpr ⟨rfl, rfl⟩)

/-- `(W ^ m) i j` is `0` or the weight of a walk from `i` to `j` with `m` edges. -/
theorem exists_walk_of_pow (W : Matrix V V (MinTropical R)) (m : ℕ) (i j : V) :
    (W ^ m) i j = 0 ∨
      ∃ l : List V, l.length = m ∧ l.getLastD i = j ∧ walkWeight W i l = (W ^ m) i j := by
  rw [pow_apply_eq_sum_walksOfLen]
  by_cases hne : (walksOfLen m i j).Nonempty
  · obtain ⟨l, hl, heq⟩ := exists_sum_eq hne (walkWeight W i)
    obtain ⟨hlen, hlast⟩ := mem_walksOfLen.mp hl
    exact Or.inr ⟨l, hlen, hlast, heq.symm⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    exact Or.inl (by simp [hne])

/-- `((1 + W) ^ k) i j` is at most the weight of every walk from `i` to `j` with at most `k`
edges. -/
theorem one_add_pow_apply_le (W : Matrix V V (MinTropical R)) (k : ℕ) (i : V) (l : List V)
    (hl : l.length ≤ k) : ((1 + W) ^ k) i (l.getLastD i) ≤ walkWeight W i l := by
  rw [one_add_pow_apply_eq_sum_walksLe]
  exact sum_le_of_mem _ (mem_walksLe.mpr ⟨hl, rfl⟩)

/-- `((1 + W) ^ k) i j` is `0` or the weight of a walk from `i` to `j` with at most `k` edges. -/
theorem exists_walk_of_one_add_pow (W : Matrix V V (MinTropical R)) (k : ℕ) (i j : V) :
    ((1 + W) ^ k) i j = 0 ∨
      ∃ l : List V, l.length ≤ k ∧ l.getLastD i = j ∧ walkWeight W i l = ((1 + W) ^ k) i j := by
  rw [one_add_pow_apply_eq_sum_walksLe]
  by_cases hne : (walksLe k i j).Nonempty
  · obtain ⟨l, hl, heq⟩ := exists_sum_eq hne (walkWeight W i)
    obtain ⟨hlen, hlast⟩ := mem_walksLe.mp hl
    exact Or.inr ⟨l, hlen, hlast, heq.symm⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    exact Or.inl (by simp [hne])

variable {W : Matrix V V (MinTropical R)}

/-- **Shortest distances as tropical powers.** Without negative cycles, `(1 + W) ^ k` is the
shortest-distance matrix of `W` for every `k ≥ card V - 1`. -/
theorem isShortestDistances_one_add_pow (hW : NoNegCycle W) {k : ℕ}
    (hk : Fintype.card V - 1 ≤ k) : IsShortestDistances W ((1 + W) ^ k) := by
  have heq : (1 + W) ^ k = simpleWalkSum W := Matrix.ext fun i j =>
    one_add_pow_apply_eq_simpleWalkSum (cycleAbsorbed_iff_noNegCycle.mpr hW) hk i j
  rw [heq]
  exact isShortestDistances_simpleWalkSum hW

/-- Without negative cycles the powers of `1 + W` are constant from `card V - 1` on. -/
theorem one_add_pow_eq_of_le (hW : NoNegCycle W) {k : ℕ} (hk : Fintype.card V - 1 ≤ k) :
    (1 + W) ^ k = (1 + W) ^ (Fintype.card V - 1) :=
  one_add_pow_eq_of_cycleAbsorbed (cycleAbsorbed_iff_noNegCycle.mpr hW) hk

/-- Without negative cycles, `withOneDiag W ^ k` is the shortest-distance matrix of `W` for every
`k ≥ card V - 1`. -/
theorem isShortestDistances_withOneDiag_pow (hW : NoNegCycle W) {k : ℕ}
    (hk : Fintype.card V - 1 ≤ k) : IsShortestDistances W (withOneDiag W ^ k) :=
  one_add_eq_withOneDiag hW ▸ isShortestDistances_one_add_pow hW hk

/-- **Negative-cycle detection.** `W` has no negative cycles iff every diagonal entry of
`(1 + W) ^ card V` is at least `1`, the tropical `0`. -/
theorem noNegCycle_iff_one_le_one_add_pow_diag :
    NoNegCycle W ↔ ∀ i, 1 ≤ ((1 + W) ^ Fintype.card V) i i := by
  rw [← cycleAbsorbed_iff_noNegCycle, cycleAbsorbed_iff_one_add_pow_diag]
  exact forall_congr' fun _ => ⟨fun h => h ▸ add_le_right _ _, fun h => MinTropical.add_eq_left h⟩

instance [DecidableLE R] : DecidablePred (NoNegCycle (R := R) (V := V)) := fun _ =>
  decidable_of_iff _ noNegCycle_iff_one_le_one_add_pow_diag.symm

end Cslib.Algorithms.ShortestPaths
