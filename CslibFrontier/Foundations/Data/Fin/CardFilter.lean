/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Data/Fintype/Fin.lean`)

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Choose.Basic
import CslibFrontier.Foundations.Data.Finset.Quotient
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Sum

/-!
# Counting the indices of `Fin n` in thresholds, intervals, and strictly ordered pairs

Exact counts and fiber bounds for common predicates on `Fin n`, complementing Mathlib's
`Fin.card_filter_val_lt` (which counts indices below a threshold `m` as `min n m`). The upper
tail count `Cslib.ForMathlib.Fin.card_filter_le_val` uses truncated subtraction `n - m` and so
needs no bound relating `m` and `n`; the threshold and half-open interval specializations simplify
the count when the upper endpoint is at most `n`.

## Main results

* `Cslib.ForMathlib.Fin.card_filter_le_val`: the indices `i : Fin n` with `m ≤ i` number `n - m`.
* `Fin.card_filter_val_lt_of_le`: the indices `i : Fin n` with `i < m` number `m` when `m ≤ n`.
* `Fin.card_filter_val_Ico`: the indices `i : Fin n` in `[a, b)` number `b - a` when `b ≤ n`.
* `Fin.card_filter_div_eq_le`: each quotient fiber `{i : Fin n | (i : ℕ) / b = j}` has size at
  most `b` for `0 < b`.
* `Fin.card_lt_pairs_eq_choose_two`: the strictly increasing pairs `(a, b) : Fin m × Fin m` number
  `Nat.choose m 2`.
-/

public section

open Fin Finset

namespace Cslib.ForMathlib.Fin

/-- The indices of `Fin n` at or above `m` number `n - m`. -/
theorem card_filter_le_val {n : ℕ} (m : ℕ) : #{i : Fin n | m ≤ (i : ℕ)} = n - m := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) fun i => (i : ℕ) < m
  simp only [not_lt, card_filter_val_lt, card_univ, Fintype.card_fin] at h
  omega

end Cslib.ForMathlib.Fin

namespace Fin

/-! ### Thresholds and intervals -/

/-- The indices of `Fin n` strictly below `m ≤ n` number `m`. -/
theorem card_filter_val_lt_of_le {n m : ℕ} (hmn : m ≤ n) :
    #{i : Fin n | (i : ℕ) < m} = m := by
  rw [card_filter_val_lt, min_eq_right hmn]

/-- The indices of `Fin n` in the half-open interval `[a, b)` with `b ≤ n` number `b - a`. -/
theorem card_filter_val_Ico {n a b : ℕ} (hbn : b ≤ n) :
    #{i : Fin n | a ≤ (i : ℕ) ∧ (i : ℕ) < b} = b - a := by
  have h : #{i : Fin n | (i : ℕ) < b} =
      #{i : Fin n | a ≤ (i : ℕ) ∧ (i : ℕ) < b} + #{i : Fin n | (i : ℕ) < min a b} := by
    rw [← card_union_of_disjoint]
    · congr 1
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_union, lt_min_iff]
      omega
    · rw [disjoint_filter]
      intro i _ h1 h2
      simp only [lt_min_iff] at h2
      omega
  rw [card_filter_val_lt, card_filter_val_lt] at h
  omega

/-! ### Quotient fibers and ordered pairs -/

/-- At most `b` indices `i : Fin n` satisfy `(i : ℕ) / b = j` for `0 < b`. -/
theorem card_filter_div_eq_le {n b : ℕ} (hb : 0 < b) (j : ℕ) :
    #{i : Fin n | (i : ℕ) / b = j} ≤ b :=
  Cslib.ForMathlib.Finset.card_filter_div_eq_le Finset.univ (fun _ _ _ _ h => Fin.ext h) hb j

/-- The number of strictly increasing pairs `(a, b) : Fin m × Fin m` is `Nat.choose m 2`. -/
theorem card_lt_pairs_eq_choose_two (m : ℕ) :
    #{p : Fin m × Fin m | p.1 < p.2} = Nat.choose m 2 := by
  have hcard : #{p : Fin m × Fin m | p.1 < p.2} = ∑ j : Fin m, (Finset.Iio j).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [← Finset.card_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
  rw [hcard]
  simp only [Fin.card_Iio, Fin.sum_univ_eq_sum_range (fun k => k) m, Finset.sum_range_id,
    Nat.choose_two_right]

end Fin
