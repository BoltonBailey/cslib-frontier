/-
Copyright (c) 2026 Samuel Schlesinger, Iulian Birlica. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Iulian Birlica
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Data/Finset/FirstMissing.lean`)

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Card

/-!
# Bounded search for a missing natural number

`Cslib.ForMathlib.Finset.firstMissing bound used` searches `{0, …, bound}` in increasing order for
a number outside `used`, returning zero when the entire interval is occupied. If
`used.card ≤ bound`, the search succeeds. This operation is shared by sequential and distributed
graph coloring.

## Main definitions

* `Cslib.ForMathlib.Finset.firstMissing`: bounded smallest-unused-number search.

## Main results

* `Cslib.ForMathlib.Finset.firstMissing_lt`: the result always lies in `{0, …, bound}`.
* `Cslib.ForMathlib.Finset.firstMissing_notMem`: the result is missing whenever the bound is at
  least the cardinality of the excluded set.
* `Cslib.ForMathlib.Finset.mem_of_lt_firstMissing`: minimality characterization—every natural number
  below the result lies in the excluded set.
-/

public section

namespace Cslib.ForMathlib.Finset

open _root_.Finset

/-- The smallest natural number in `{0, …, bound}` not belonging to `used` (defaulting to `0` when
all `bound + 1` values lie in `used`, which never occurs when `used.card ≤ bound`). -/
@[expose] def firstMissing (bound : ℕ) (used : Finset ℕ) : ℕ :=
  ((List.range (bound + 1)).find? fun c => decide (c ∉ used)).getD 0

/-- `firstMissing bound used` always lies in `{0, …, bound}`. -/
theorem firstMissing_lt (bound : ℕ) (used : Finset ℕ) : firstMissing bound used < bound + 1 := by
  unfold firstMissing
  cases h : (List.range (bound + 1)).find? (fun c => decide (c ∉ used)) with
  | none => exact Nat.succ_pos bound
  | some c => exact List.mem_range.1 (List.mem_of_find?_eq_some h)

/-- Whenever at most `bound` values are excluded (`used.card ≤ bound`), `firstMissing bound used`
is absent from `used`. -/
theorem firstMissing_notMem {bound : ℕ} {used : Finset ℕ} (hcard : used.card ≤ bound) :
    firstMissing bound used ∉ used := by
  unfold firstMissing
  cases h : (List.range (bound + 1)).find? (fun c => decide (c ∉ used)) with
  | none =>
    have hle := _root_.Finset.card_le_card (s := _root_.Finset.range (bound + 1)) fun c hc => by
      simpa using List.find?_eq_none.1 h c (List.mem_range.2 (_root_.Finset.mem_range.1 hc))
    rw [_root_.Finset.card_range] at hle
    omega
  | some c => simpa using List.find?_some h

/-- Every natural number smaller than the returned value belongs to the excluded set. This
also holds in the fallback case, where the returned value is zero. -/
theorem mem_of_lt_firstMissing {bound n : ℕ} {used : Finset ℕ}
    (hn : n < firstMissing bound used) : n ∈ used := by
  unfold firstMissing at hn
  cases h : (List.range (bound + 1)).find? (fun c => decide (c ∉ used)) with
  | none => simp only [h, Option.getD_none, Nat.not_lt_zero] at hn
  | some c =>
    simp only [h, Option.getD_some] at hn
    obtain ⟨-, i, hi, heq, hbefore⟩ := List.find?_eq_some_iff_getElem.mp h
    simp only [List.getElem_range] at heq
    subst c
    have := hbefore n hn
    simpa using this

end Cslib.ForMathlib.Finset
