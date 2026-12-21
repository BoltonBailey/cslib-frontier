/-
Copyright (c) 2026 Sam McGuire, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.ErasureDistance
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Data.Finset.Prod
public import Mathlib.Logic.Equiv.Prod

/-!
# Errors and erasures for grouped outer symbols

An inner encoder may take a whole group of outer symbols as one letter.
The layout `e` assigns every pair of a group and a position within it to an outer
coordinate. The grouped code in this original formalization is the preimage
`{x | (groupSymbols e).symm x ∈ C}`, so membership is decided on the original code.

For uniform groups of size `h`, a wrong group costs at most `2h` and an erased
group costs `h`. The original decoder therefore supplies the outer decoder premise
in `gmdDecode_eq` for the grouped alphabet at threshold `⌈D / h⌉`. The grouping
argument is an original application of the mixed criterion in [Roth2006], §12.2,
pp. 367–371, (12.2) and Figure 12.1.

## Main results

* `le_minDist_groupSymbols` transfers the minimum distance lower bound.
* `groupedDecode_eq` transfers the mixed decoding guarantee at the same threshold.
-/

public section

namespace Cslib.Code

open Finset

variable {ι μ ν A : Type*}

/-- Group a word according to `e`, sending `c` to `fun i j => c (e (i, j))`.
The inverse ungroups `w` as `Function.uncurry w ∘ e.symm`. -/
@[expose] def groupSymbols (e : ι × μ ≃ ν) : (ν → A) ≃ (ι → μ → A) :=
  (e.symm.arrowCongr (Equiv.refl A)).trans (Equiv.curry ι μ A)

variable [Fintype μ]

/-- Erase every coordinate of an erased group, decode in the original layout,
then group the result again. -/
@[expose] def groupedDecode (e : ι × μ ≃ ν) (outer : Finset ν → (ν → A) → ν → A)
    (E : Finset ι) (w : ι → μ → A) : ι → μ → A :=
  groupSymbols e (outer ((E ×ˢ univ).map e.toEmbedding) ((groupSymbols e).symm w))

variable [Fintype ι] [Fintype ν] [DecidableEq ι] [DecidableEq ν] [DecidableEq A]

/-- A wrong group contains at most one error per position. An erased group
contributes exactly its size to the erasure count and no errors. -/
private theorem mixedErrors_ungroup_le (e : ι × μ ≃ ν) (E : Finset ι) (w z : ι → μ → A) :
    2 * #(disagreementsOutside ((E ×ˢ univ).map e.toEmbedding)
        ((groupSymbols e).symm w) ((groupSymbols e).symm z)) +
      #((E ×ˢ univ).map e.toEmbedding) ≤
    Fintype.card μ * (2 * #(disagreementsOutside E w z) + #E) := by
  have hsub : disagreementsOutside ((E ×ˢ univ).map e.toEmbedding)
      ((groupSymbols e).symm w) ((groupSymbols e).symm z) ⊆
      (disagreementsOutside E w z ×ˢ univ).map e.toEmbedding := by
    intro k hk
    obtain ⟨_, hE, hne⟩ := mem_filter.mp hk
    rw [mem_map_equiv, mem_product]
    refine ⟨mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, mem_univ _⟩
    · exact fun hi => hE (mem_map_equiv.mpr (mem_product.mpr ⟨hi, mem_univ _⟩))
    · exact fun heq => hne (congrFun heq (e.symm k).2)
  have h := card_le_card hsub
  rw [card_map, card_product, card_univ, Nat.mul_comm] at h
  rw [card_map, card_product, card_univ, Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm #E]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 h) _

variable {C : Set (ν → A)} {D : ℕ}

omit [DecidableEq ι] [DecidableEq ν] in
/-- A distance lower bound for the original code gives a lower bound for the
grouped code by ceiling division. -/
theorem le_minDist_groupSymbols (e : ι × μ ≃ ν) (hC : (D : ℕ∞) ≤ minDist C) :
    ((D ⌈/⌉ Fintype.card μ : ℕ) : ℕ∞) ≤ minDist {x | (groupSymbols e).symm x ∈ C} := by
  refine le_minDist_iff.mpr fun w hw z hz hne => Nat.cast_le.mpr ?_
  rcases Nat.eq_zero_or_pos (Fintype.card μ) with hμ | hμ
  · simp [hμ]
  refine (ceilDiv_le_iff_le_mul hμ).mpr ?_
  have h := le_minDist_iff.mp hC _ hw _ hz ((groupSymbols e).symm.injective.ne hne)
  apply (Nat.cast_le.mp h).trans
  classical
  have hb := mixedErrors_ungroup_le e ∅ w z
  simpa only [empty_product, map_empty, card_disagreementsOutside_empty, card_empty,
    Nat.add_zero, Nat.mul_left_comm (Fintype.card μ), Nat.mul_le_mul_left_iff (by decide : 0 < 2)]
    using hb

/-- A decoder that corrects every mixed cost below `D` corrects every grouped
cost below `D ⌈/⌉ Fintype.card μ` after expanding erasures. -/
theorem groupedDecode_eq (e : ι × μ ≃ ν) {outer : Finset ν → (ν → A) → ν → A}
    (hout : ∀ E w z, z ∈ C → 2 * #(disagreementsOutside E w z) + #E < D → outer E w = z)
    (E : Finset ι) (w z : ι → μ → A) (hz : z ∈ {x | (groupSymbols e).symm x ∈ C})
    (h : 2 * #(disagreementsOutside E w z) + #E < D ⌈/⌉ Fintype.card μ) :
    groupedDecode e outer E w = z := by
  rcases Nat.eq_zero_or_pos (Fintype.card μ) with hμ | hμ
  · simp [hμ] at h
  have hcost := (mixedErrors_ungroup_le e E w z).trans_lt
    (lt_of_not_ge (mt (ceilDiv_le_iff_le_mul hμ).mpr h.not_ge))
  exact (groupSymbols e).eq_symm_apply.mp (hout _ _ _ hz hcost)

end Cslib.Code
