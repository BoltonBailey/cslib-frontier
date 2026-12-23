/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Sort.Cole.Ranks
import Mathlib.Order.SuccPred.IntervalSucc
import Mathlib.Order.SuccPred.Nat

/-!
# Exclusive bucket assignment and rank refinement

Known ranks of neighboring pivots delimit a consecutive window of possible
positions. The intervals for different pivots are disjoint, including when
an interval is empty. A rank is then recovered by counting the smaller
entries starting at the lower end of its window.

## Main results

* `bucket_exists_unique` locates each position in a unique pair of consecutive cuts.
* `window_size` bounds a refined interval by six entries under the density condition.
  `rank_of_window` recovers the exact rank by counting in that interval.
-/

public section

namespace Cslib.Algorithms.Cole

open Finset (orderedRank)

variable {α : Type*} [LinearOrder α]

/-- A position in a monotone array of cuts belongs to at most one bucket. -/
theorem bucket_eq_of_mem {cuts : ℕ → ℕ} (ordered : Monotone cuts) {i j p : ℕ}
    (hi : p ∈ Set.Ico (cuts i) (cuts (i + 1))) (hj : p ∈ Set.Ico (cuts j) (cuts (j + 1))) :
    i = j := by
  by_contra ne
  exact Set.disjoint_left.mp (ordered.pairwise_disjoint_on_Ico_succ ne) hi hj

/-- Consecutive rank cuts partition the destination array. This includes the
single interval between two virtual cuts when the pivot array is empty. -/
theorem bucket_exists_unique {slots : ℕ} {cuts : ℕ → ℕ} (ordered : Monotone cuts)
    (head : cuts 0 = 0) {p : ℕ} (inBounds : p < cuts slots) :
    ∃! i : Fin slots, cuts i.val ≤ p ∧ p < cuts (i.val + 1) := by
  have existsCut : ∃ k, p < cuts k := ⟨slots, inBounds⟩
  let k := Nat.find existsCut
  have hk : p < cuts k := Nat.find_spec existsCut
  have kLe : k ≤ slots := Nat.find_min' existsCut inBounds
  have nz : k ≠ 0 := fun zero => (Nat.not_lt_zero p) (by rwa [zero, head] at hk)
  let i : Fin slots := ⟨k - 1, by omega⟩
  have earlier : i.val < k := Nat.sub_lt (Nat.pos_of_ne_zero nz) Nat.one_pos
  have belongs : p ∈ Set.Ico (cuts i.val) (cuts (i.val + 1)) :=
    ⟨Nat.le_of_not_gt (Nat.find_min existsCut earlier), by
      change p < cuts (k - 1 + 1)
      rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero nz)]⟩
  exact ⟨i, belongs, fun _ hj => Fin.ext (bucket_eq_of_mem ordered hj belongs)⟩

/-- A pivot interval containing at most one old entry needs at most six
comparisons in a stream satisfying the density invariant. -/
theorem window_size {old new : Finset α} (density : HasDensity old new)
    {low high : α} (ordered : low ≤ high) (one : intervalCount old low high ≤ 1) :
    orderedRank new high - orderedRank new low ≤ 6 :=
  (density ordered).trans (by change 2 * intervalCount old low high + 4 ≤ 6; omega)

/-- The exact rank is the known lower bound plus the number of smaller entries
in a fixed-size window. Padding the window does not change the count. -/
theorem rank_of_window (entries : Finset α) (query : α) {start stop budget : ℕ}
    (lower : start ≤ orderedRank entries query) (upper : orderedRank entries query ≤ stop)
    (space : stop ≤ entries.card) (width : stop - start ≤ budget) :
    orderedRank entries query =
      start + ((Finset.range budget).filter fun i =>
        if h : start + i < stop then
          entries.orderEmbOfFin rfl ⟨start + i, h.trans_le space⟩ < query
        else False).card := by
  have rangeEq : ((Finset.range budget).filter fun i =>
        if h : start + i < stop then
          entries.orderEmbOfFin rfl ⟨start + i, h.trans_le space⟩ < query
        else False) = Finset.range (orderedRank entries query - start) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, hit⟩
      split at hit
      · have := (entry_lt_iff _ _ _).mp hit
        change start + i < orderedRank entries query at this
        omega
      · contradiction
    · intro within
      have probe : start + i < stop := by omega
      exact ⟨by omega, by
        rw [dite_eq_left probe, entry_lt_iff]
        change start + i < orderedRank entries query
        omega⟩
  rw [rangeEq, Finset.card_range, Nat.add_sub_of_le lower]

end Cslib.Algorithms.Cole
