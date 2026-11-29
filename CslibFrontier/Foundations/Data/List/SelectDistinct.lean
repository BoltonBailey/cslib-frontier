/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Card
import CslibFrontier.Foundations.Data.List.EraseDups
import Mathlib.Data.List.GetD

/-!
# Selecting distinct list entries by a mask

`Cslib.Complexity.selectDistinct l w` keeps the entry at position `i` of `l` when bit `i` of `w`
is `true` and `i` is the first occurrence of that entry in `l`. Missing bits are `false`, and bits
beyond the length of `l` are ignored. Unlike `Cslib.Complexity.maskSelect`, which keeps every
selected position and so selects sub-multisets, a repeated entry is selected at most once, so the
selection is duplicate-free (`nodup_selectDistinct`) and describes a set. Selecting with a full mask
of `true` bits lists the distinct entries of `l` in the order of their first occurrences
(`mem_selectDistinct_replicate`, `length_selectDistinct_replicate`).

## Main definitions

* `Cslib.Complexity.selectDistinct`: the distinct entries of a list selected by a mask.

## Main results

* `Cslib.Complexity.mem_selectDistinct`, `Cslib.Complexity.nodup_selectDistinct`: membership and
  duplicate-freeness of the selected entries.
* `Cslib.Complexity.selectDistinct_replicate_eq_eraseDups`: a full mask keeps first occurrences.
* `Cslib.Complexity.mem_selectDistinct_replicate`,
  `Cslib.Complexity.length_selectDistinct_replicate`: the full mask selects every distinct entry of
  `l` once.
-/

@[expose] public section

namespace Cslib.Complexity

variable {γ : Type*} [DecidableEq γ]

/-- The distinct entries of `l` selected by the mask `w`: position `i` of `l` is kept when bit `i`
of `w` is `true` and `i` is the first occurrence of its entry in `l`. Missing bits are `false`, and
bits beyond the length of `l` are ignored. Unlike `Cslib.Complexity.maskSelect`, which keeps every
selected position and so selects sub-multisets, a repeated entry is selected at most once, so the
selection describes a set. -/
def selectDistinct (l : List γ) (w : List Bool) : List γ :=
  (l.zipIdx.filter fun e => w.getD e.2 false && decide (l.idxOf e.1 = e.2)).map Prod.fst

private theorem selectDistinct_eq_filter_eraseDups (l : List γ) (w : List Bool) :
    selectDistinct l w = l.eraseDups.filter (fun x => w.getD (l.idxOf x) false) := by
  simp only [selectDistinct, List.eraseDups_eq_map_fst_filter_zipIdx, List.filter_map,
    List.filter_filter, Function.comp_def]
  exact congrArg (List.map Prod.fst) (List.filter_congr fun p _ => by
    by_cases h : l.idxOf p.1 = p.2 <;> simp [h])

/-- An entry `v` belongs to `selectDistinct l w` iff `v ∈ l` and the mask bit at the first
occurrence `l.idxOf v` is `true`. -/
theorem mem_selectDistinct {l : List γ} {w : List Bool} {v : γ} :
    v ∈ selectDistinct l w ↔ v ∈ l ∧ w.getD (l.idxOf v) false = true := by
  simp only [selectDistinct_eq_filter_eraseDups, List.mem_filter, List.mem_eraseDups]

/-- `selectDistinct l w` contains no duplicate entries. -/
theorem nodup_selectDistinct (l : List γ) (w : List Bool) : (selectDistinct l w).Nodup := by
  rw [selectDistinct_eq_filter_eraseDups]
  exact (List.nodup_eraseDups l).filter _

/-- The full mask gives the entries in order of first occurrence. -/
theorem selectDistinct_replicate_eq_eraseDups (l : List γ) :
    selectDistinct l (List.replicate l.length true) = l.eraseDups := by
  rw [selectDistinct_eq_filter_eraseDups]
  exact List.filter_eq_self.mpr fun a ha => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate_of_lt
      (List.idxOf_lt_length_of_mem (List.mem_eraseDups.mp ha))]
    rfl

/-- The full mask selects every entry of `l`, at its first occurrence. -/
theorem mem_selectDistinct_replicate {l : List γ} {v : γ} :
    v ∈ selectDistinct l (List.replicate l.length true) ↔ v ∈ l := by
  rw [selectDistinct_replicate_eq_eraseDups, List.mem_eraseDups]

/-- The full mask selects as many entries as `l` has distinct entries. -/
theorem length_selectDistinct_replicate (l : List γ) :
    (selectDistinct l (List.replicate l.length true)).length = l.toFinset.card := by
  rw [selectDistinct_replicate_eq_eraseDups, List.length_eraseDups]

end Cslib.Complexity
