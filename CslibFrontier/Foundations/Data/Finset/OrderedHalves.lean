/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Card
import CslibFrontier.Foundations.Data.Finset.TopSelection

/-!
# Splitting an even finite set by score

Selecting the largest half of the scores with `List.selectLargest` fixes how ties at the median
are broken. Every element belongs to exactly one half, so intersection counts add for any set.

## Main results

* `Cslib.ForMathlib.Finset.exists_ordered_halves`: an exact split for any even cardinality.
-/

public section

namespace Cslib.ForMathlib.Finset

open _root_.Finset

/-- Split into two equally large sets ordered by score. The same split accounts for every
set `S`, even if every element has the same score. -/
theorem exists_ordered_halves {X Y : Type*} [DecidableEq X] [LinearOrder Y] (U : Finset X)
    (hU : 2 ∣ U.card) (score : X → Y) :
    ∃ U₀ U₁ : Finset X, U₀ ∪ U₁ = U ∧
      (∀ S : Finset X, (S ∩ U₀).card + (S ∩ U₁).card = (S ∩ U).card) ∧
      2 * U₀.card = U.card ∧ 2 * U₁.card = U.card ∧
      ∀ a ∈ U₀, ∀ b ∈ U₁, score a ≤ score b := by
  obtain ⟨k, hk⟩ := hU
  let B := List.selectLargest score k U.toList
  have hsub : B ⊆ U := by
    intro b hb
    apply mem_toList.mp
    exact List.mem_mergeSort.mp (List.mem_of_mem_take (List.mem_toFinset.mp hb))
  have hcard : B.card = k := by
    unfold B
    rw [List.card_selectLargest score k U.nodup_toList, length_toList]
    omega
  refine ⟨U \ B, B, sdiff_union_of_subset hsub, ?_, ?_, by omega, ?_⟩
  · intro S
    rw [← card_union_of_disjoint (sdiff_disjoint.mono inter_subset_right inter_subset_right),
      ← inter_union_distrib_left, sdiff_union_of_subset hsub]
  · rw [card_sdiff_of_subset hsub]
    omega
  · intro a ha b hb
    exact List.weight_le_of_notMem_selectLargest score k U.toList
      (mem_toList.mpr (mem_sdiff.mp ha).1) (mem_sdiff.mp ha).2 hb

end Cslib.ForMathlib.Finset
